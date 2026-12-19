use clap::Parser;
use logicrs::Lit;
use rIC3::{
    Engine, McResult, McState,
    bmc::BMC,
    cegar::Cegar,
    config::EngineConfig,
    ic3::IC3,
    kind::Kind,
    mp::MultiProp,
    polynexus::PolyNexus,
    tracer::state_channel_tracer,
    transys::{
        Transys, TransysIf,
        certify::{BlCex, BlProof, Restore},
    },
    wlbmc::WlBMC,
    wlkind::WlKind,
};
use std::{io::Write, process::Command};

/// 4-bit counter from zero:
/// - bad 0: cnt > 15 (unreachable -> UNSAT)
/// - bad 1: cnt == 3 (reachable at depth 3 -> SAT)
/// - bad 2: cnt == 100 (unreachable in 4-bit, wait: 100 > 15; use 8-bit counter: cnt == 255 -> UNSAT if bounded? No, saturating counter: cnt < 10 ? cnt + 1 : cnt)
/// Using saturating counter up to 10:
/// - bad 0: cnt > 10 (UNSAT)
/// - bad 1: cnt == 3 (SAT at depth 3)
/// - bad 2: cnt > 11 (UNSAT)
const MULTI_BTOR: &str = "1 sort bitvec 4
2 sort bitvec 1
3 state 1 cnt
4 zero 1
5 one 1
6 constd 1 10
7 constd 1 3
8 constd 1 11
9 init 1 3 4
10 ult 2 3 6
11 add 1 3 5
12 ite 1 10 11 3
13 next 1 3 12
14 ugt 2 3 6
15 eq 2 3 7
16 ugt 2 3 8
17 bad 14
18 bad 15
19 bad 16
";

/// Multi-property ASCII AIGER:
/// - latch 1 (lit 2): stays 0 -> bad 0 (lit 2) is UNSAT
/// - latch 2 (lit 4): toggles 0 -> 1 -> bad 1 (lit 4) is SAT at depth 1
const MULTI_AAG: &str = "aag 2 0 2 0 0 2
2 2
4 5
2
4
";

fn write_model(suffix: &str, content: &str) -> tempfile::NamedTempFile {
    let mut model = tempfile::Builder::new().suffix(suffix).tempfile().unwrap();
    model.write_all(content.as_bytes()).unwrap();
    model
}

fn run_cli(suffix: &str, content: &str, args: &[&str]) -> (bool, String, String) {
    let model = write_model(suffix, content);
    let output = Command::new(env!("CARGO_BIN_EXE_ric3"))
        .arg("check")
        .arg(model.path())
        .args(["--ui", "false"])
        .args(args)
        .env("RUST_LOG", "off")
        .output()
        .unwrap();
    (
        output.status.success(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

#[test]
fn cli_parses_single_and_multiple_props() {
    let cfg = EngineConfig::try_parse_from(["", "ic3"]).unwrap();
    assert!(cfg.prop.is_empty());

    let cfg = EngineConfig::try_parse_from(["", "ic3", "--prop", "2"]).unwrap();
    assert_eq!(cfg.prop, vec![2]);

    let cfg = EngineConfig::try_parse_from(["", "multi-prop", "--prop", "0,2"]).unwrap();
    assert_eq!(cfg.prop, vec![0, 2]);

    let cfg = EngineConfig::try_parse_from(["", "multi-prop", "--prop", "1", "0"]).unwrap();
    assert_eq!(cfg.prop, vec![1, 0]);

    let cfg =
        EngineConfig::try_parse_from(["", "multi-prop", "--prop", "0", "--prop", "2"]).unwrap();
    assert_eq!(cfg.prop, vec![0, 2]);
}

#[test]
fn single_prop_engines_reject_multi_prop_models_without_single_prop() {
    for engine in ["ic3", "kind", "bmc", "wl-bmc", "wl-kind", "cegar"] {
        // Without --prop on multi-prop btor
        let (ok, stdout, stderr) = run_cli(".btor2", MULTI_BTOR, &[engine]);
        assert!(
            !ok && (stdout.clone() + &stderr)
                .contains("current engine does not support solving multiple properties"),
            "engine={engine} without --prop should fail:\n{stdout}\n{stderr}"
        );

        // With multiple --prop (comma-separated)
        let (ok, stdout, stderr) = run_cli(".btor2", MULTI_BTOR, &[engine, "--prop", "0,1"]);
        assert!(
            !ok && (stdout.clone() + &stderr)
                .contains("current engine does not support solving multiple properties"),
            "engine={engine} with --prop 0,1 should fail:\n{stdout}\n{stderr}"
        );

        // With multiple --prop (space-separated)
        let (ok, stdout, stderr) = run_cli(".btor2", MULTI_BTOR, &[engine, "--prop", "0", "2"]);
        assert!(
            !ok && (stdout.clone() + &stderr)
                .contains("current engine does not support solving multiple properties"),
            "engine={engine} with --prop 0 2 should fail:\n{stdout}\n{stderr}"
        );
    }

    for engine in ["ic3", "kind", "bmc"] {
        // Without --prop on multi-prop aag
        let (ok, stdout, stderr) = run_cli(".aag", MULTI_AAG, &[engine]);
        assert!(
            !ok && (stdout.clone() + &stderr)
                .contains("current engine does not support solving multiple properties"),
            "engine={engine} on .aag without --prop should fail:\n{stdout}\n{stderr}"
        );

        // With multiple --prop on multi-prop aag
        let (ok, stdout, stderr) = run_cli(".aag", MULTI_AAG, &[engine, "--prop", "0,1"]);
        assert!(
            !ok && (stdout.clone() + &stderr)
                .contains("current engine does not support solving multiple properties"),
            "engine={engine} on .aag with --prop 0,1 should fail:\n{stdout}\n{stderr}"
        );
    }
}

#[test]
fn single_prop_engines_check_selected_prop_on_multi_prop_models() {
    let mut engines = vec!["ic3", "kind", "cegar"];
    if bitwuzla::Bitwuzla::is_available() {
        engines.push("wl-kind");
    }
    for engine in engines {
        let (ok, stdout, stderr) = run_cli(".btor2", MULTI_BTOR, &[engine, "--prop", "0"]);
        assert!(ok, "engine={engine}\n{stdout}\n{stderr}");
        assert_eq!(stdout.trim(), "P0: UNSAT", "engine={engine}");

        let (ok, stdout, stderr) = run_cli(".btor2", MULTI_BTOR, &[engine, "--prop", "1"]);
        assert!(ok, "engine={engine}\n{stdout}\n{stderr}");
        assert_eq!(stdout.trim(), "P1: SAT(3)", "engine={engine}");
    }

    let mut bmc_engines = vec!["bmc"];
    if bitwuzla::Bitwuzla::is_available() {
        bmc_engines.push("wl-bmc");
    }
    for engine in bmc_engines {
        let (ok, stdout, stderr) =
            run_cli(".btor2", MULTI_BTOR, &[engine, "--prop", "0", "--end", "5"]);
        assert!(ok, "engine={engine}\n{stdout}\n{stderr}");
        assert_eq!(stdout.trim(), "P0: UNKNOWN(5)", "engine={engine}");

        let (ok, stdout, stderr) =
            run_cli(".btor2", MULTI_BTOR, &[engine, "--prop", "1", "--end", "5"]);
        assert!(ok, "engine={engine}\n{stdout}\n{stderr}");
        assert_eq!(stdout.trim(), "P1: SAT(3)", "engine={engine}");
    }

    for engine in ["ic3", "kind"] {
        let (ok, stdout, stderr) = run_cli(".aag", MULTI_AAG, &[engine, "--prop", "0"]);
        assert!(ok, "engine={engine}\n{stdout}\n{stderr}");
        assert_eq!(stdout.trim(), "P0: UNSAT", "engine={engine}");

        let (ok, stdout, stderr) = run_cli(".aag", MULTI_AAG, &[engine, "--prop", "1"]);
        assert!(ok, "engine={engine}\n{stdout}\n{stderr}");
        assert_eq!(stdout.trim(), "P1: SAT(1)", "engine={engine}");
    }
}

#[test]
fn invalid_prop_ids_are_rejected() {
    let (ok, stdout, stderr) = run_cli(".btor2", MULTI_BTOR, &["ic3", "--prop", "5"]);
    assert!(
        !ok && (stdout + &stderr).contains("out of range"),
        "{stderr}"
    );

    let (ok, stdout, stderr) = run_cli(".btor2", MULTI_BTOR, &["multi-prop", "--prop", "0,0"]);
    assert!(
        !ok && (stdout + &stderr).contains("duplicate property ID 0"),
        "{stderr}"
    );
}

#[test]
fn multi_prop_engine_checks_all_or_selected_props() {
    // No --prop checks all 3 properties
    let (ok, stdout, stderr) = run_cli(".btor2", MULTI_BTOR, &["multi-prop"]);
    assert!(ok, "{stdout}\n{stderr}");
    let mut lines: Vec<_> = stdout.lines().collect();
    lines.sort();
    assert_eq!(lines, vec!["P0: UNSAT", "P1: SAT(3)", "P2: UNSAT"]);

    // --prop 0,2 checks only props 0 and 2
    let (ok, stdout, stderr) = run_cli(".btor2", MULTI_BTOR, &["multi-prop", "--prop", "0,2"]);
    assert!(ok, "{stdout}\n{stderr}");
    let mut lines: Vec<_> = stdout.lines().collect();
    lines.sort();
    assert_eq!(lines, vec!["P0: UNSAT", "P2: UNSAT"]);

    // --prop 1 checks only prop 1
    let (ok, stdout, stderr) = run_cli(".btor2", MULTI_BTOR, &["multi-prop", "--prop", "1"]);
    assert!(ok, "{stdout}\n{stderr}");
    assert_eq!(stdout.trim(), "P1: SAT(3)");
}

#[test]
fn engine_trait_support_multi_prop_flags() {
    assert!(!IC3::support_multi_prop());
    assert!(!Kind::support_multi_prop());
    assert!(!BMC::support_multi_prop());
    assert!(!WlBMC::support_multi_prop());
    assert!(!WlKind::support_multi_prop());
    assert!(!Cegar::support_multi_prop());
    assert!(MultiProp::support_multi_prop());
    assert!(PolyNexus::support_multi_prop());
}

#[test]
fn transys_filter_props_maintains_restore_mappings() {
    let mut ts = Transys::new();
    let v0 = ts.new_var().lit();
    let v1 = ts.new_var().lit();
    let v2 = ts.new_var().lit();
    ts.bad.extend([v0, v1, v2]);

    let ots = ts.clone();
    let mut rst = Restore::new(&ts);

    // Empty filter is a no-op
    ts.filter_props(&[], false, &mut rst);
    assert_eq!(ts.bad.as_slice(), &[v0, v1, v2]);
    assert_eq!(
        (0..3).map(|p| rst.bwd_prop(p)).collect::<Vec<_>>(),
        [0, 1, 2]
    );

    // Filter to [2, 0]
    ts.filter_props(&[2, 0], false, &mut rst);
    assert_eq!(ts.bad.as_slice(), &[v2, v0]);
    assert_eq!(rst.bwd_prop(0), 2);
    assert_eq!(rst.bwd_prop(1), 0);
    assert_eq!(rst.fwd_prop(2), 0);
    assert_eq!(rst.fwd_prop(0), 1);
    assert_eq!(rst.try_fwd_prop(1), None);

    // Chained filter [1] -> original prop 0
    ts.filter_props(&[1], false, &mut rst);
    assert_eq!(ts.bad.as_slice(), &[v0]);
    assert_eq!(rst.bwd_prop(0), 0);
    assert_eq!(rst.fwd_prop(0), 0);
    assert_eq!(rst.try_fwd_prop(2), None);

    // Check restore_cex / forward_cex / restore_proof prop mapping on [2, 1]
    let mut ts = ots.clone();
    let mut rst = Restore::new(&ts);
    ts.filter_props(&[2, 1], false, &mut rst);
    let mut cex = BlCex::new();
    cex.prop = 1;
    let restored_cex = rst.restore_cex(&cex);
    assert_eq!(restored_cex.prop, 1);
    let forwarded_cex = rst.forward_cex(&restored_cex);
    assert_eq!(forwarded_cex.prop, 1);

    let mut cex0 = BlCex::new();
    cex0.prop = 0;
    let restored_cex0 = rst.restore_cex(&cex0);
    assert_eq!(restored_cex0.prop, 2);
    assert_eq!(rst.forward_cex(&restored_cex0).prop, 0);

    let mut proof = BlProof::new(ts);
    proof.prop = 0;
    assert_eq!(rst.restore_proof(proof, &ots).prop, 2);
}

#[test]
fn single_prop_engines_trace_input_prop_id() {
    let mut ts = Transys::new();
    let v = ts.new_var();
    ts.add_latch(v, Some(Lit::FALSE), v.lit());
    ts.bad.extend([v.lit(), !v.lit()]);

    let mut cfg = EngineConfig::try_parse_from(["", "ic3", "--prop", "1"])
        .unwrap()
        .into_ic3()
        .unwrap();
    cfg.end = 1;
    let mut ic3 = IC3::new(cfg, ts.clone(), Default::default());
    let (tx, rx) = state_channel_tracer();
    ic3.add_tracer(Box::new(tx));
    let res = ic3.check();
    assert_eq!(res[1], McResult::SAT(0));
    let events: Vec<_> = rx.try_iter().collect();
    assert!(!events.is_empty());
    assert!(events.iter().all(|(p, _)| *p == 1), "{events:?}");
    assert!(events.contains(&(1, McState::Finished(McResult::SAT(0)))));
}

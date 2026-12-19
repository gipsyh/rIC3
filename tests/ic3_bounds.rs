use std::{io::Write, process::Command};

/// 8-bit counter from zero; bad when equal to `bad`, i.e. at depth `bad`.
fn counter_model(bad: u8) -> tempfile::NamedTempFile {
    let mut model = tempfile::Builder::new()
        .suffix(".btor2")
        .tempfile()
        .unwrap();
    write!(
        model,
        "1 sort bitvec 8
2 sort bitvec 1
3 state 1 counter
4 zero 1
5 one 1
6 constd 1 {bad}
7 init 1 3 4
8 add 1 3 5
9 next 1 3 8
10 eq 2 3 6
11 bad 10
"
    )
    .unwrap();
    model
}

fn run_cli(bad: u8, args: &[&str]) -> (String, String) {
    let model = counter_model(bad);
    let output = Command::new(env!("CARGO_BIN_EXE_ric3"))
        .arg("check")
        .arg(model.path())
        .args(["--ui", "false"])
        .args(args)
        .env("RUST_LOG", "info")
        .output()
        .unwrap();
    let stdout = String::from_utf8(output.stdout).unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(output.status.success(), "{stdout}\n{stderr}");
    (stdout, stderr)
}

#[test]
fn ic3_reports_reached_bound_without_proof() {
    let (stdout, stderr) = run_cli(3, &["ic3", "--end", "2"]);
    assert_eq!(stdout, "P0: UNKNOWN(2)\n");
    assert!(
        stderr.contains("IC3 reached bound 2, stopping search"),
        "{stderr}"
    );
    assert!(!stderr.contains("proved prop"), "{stderr}");
    let progress: Vec<_> = stderr
        .lines()
        .filter_map(|line| line.split_once("IC3 checking prop 0 at "))
        .map(|(_, rest)| rest)
        .collect();
    assert_eq!(progress, ["bound 0", "bound 1", "bound 2"], "{stderr}");
    assert!(
        stderr.contains("IC3 finished prop 0 with unknown at bound 2"),
        "{stderr}"
    );
}

#[test]
fn ic3_keeps_counterexamples_found_beyond_the_bound() {
    // Obligations may hit a counterexample deeper than --end before the bound completes.
    let (stdout, stderr) = run_cli(127, &["--cex", "ic3", "--end", "99"]);
    assert!(
        stderr.contains("IC3 found a counterexample for prop 0 at depth 127"),
        "{stderr}"
    );
    assert!(stdout.starts_with("P0: SAT(127)\n"), "{stdout}");
    assert!(!stderr.contains("reached bound"), "{stderr}");
}

#[test]
fn ic3_time_limit_zero_completes_no_depth() {
    let (stdout, stderr) = run_cli(0, &["ic3", "--end", "0", "--time-limit", "0"]);
    assert_eq!(stdout, "P0: UNKNOWN\n");
    assert!(
        stderr.contains("IC3 finished prop 0 with unknown")
            && !stderr.contains("with unknown at bound"),
        "{stderr}"
    );
}

#[test]
fn unknown_does_not_request_a_certificate() {
    for engine_args in [&["ic3", "--end", "2"], &["bmc", "--end", "2"]] {
        let run = |prefix: &[&str]| run_cli(3, &[prefix, engine_args].concat());
        for option in ["--cex", "--certify"] {
            let (stdout, _) = run(&[option]);
            assert_eq!(stdout, "P0: UNKNOWN(2)\n");
        }
        let dir = tempfile::tempdir().unwrap();
        let cert = dir.path().join("bounded.cert");
        let (stdout, _) = run(&["--cert", cert.to_str().unwrap()]);
        assert_eq!(stdout, "P0: UNKNOWN(2)\n");
        assert!(!cert.exists(), "UNKNOWN must not create a certificate");
    }
}

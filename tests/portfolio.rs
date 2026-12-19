use nix::{
    sys::signal::{Signal, killpg},
    unistd::Pid,
};
use std::{
    fs,
    io::Write,
    os::unix::process::CommandExt,
    process::{Command, Stdio},
    thread,
    time::{Duration, Instant},
};

/// 4-bit saturating counter: increments up to 10; bad when > 10 (UNSAT).
const SAFE_COUNTER: &str = "1 sort bitvec 4
2 sort bitvec 1
3 state 1 cnt
4 zero 1
5 one 1
6 constd 1 10
7 init 1 3 4
8 ult 2 3 6
9 add 1 3 5
10 ite 1 8 9 3
11 next 1 3 10
12 ugt 2 3 6
13 bad 12
";

/// 4-bit wrapping counter from 0; bad when equal to 11 (SAT at depth 11).
const UNSAFE_COUNTER: &str = "1 sort bitvec 4
2 sort bitvec 1
3 state 1 cnt
4 zero 1
5 one 1
6 constd 1 11
7 init 1 3 4
8 add 1 3 5
9 next 1 3 8
10 eq 2 3 6
11 bad 10
";

/// 28-bit counter from 0; bad at 2^28 - 2 (cannot be decided within 1s).
const TIMEOUT_COUNTER: &str = "1 sort bitvec 28
2 sort bitvec 1
3 state 1 cnt
4 zero 1
5 one 1
6 constd 1 268435454
7 init 1 3 4
8 add 1 3 5
9 next 1 3 8
10 eq 2 3 6
11 bad 10
";

fn run_portfolio(model_content: &str, args: &[&str], watchdog: Duration) -> (bool, String, String) {
    let mut model = tempfile::Builder::new()
        .suffix(".btor2")
        .tempfile()
        .unwrap();
    model.write_all(model_content.as_bytes()).unwrap();

    let mut command = Command::new(env!("CARGO_BIN_EXE_ric3"));
    command
        .arg("check")
        .arg(model.path())
        .args(["--ui", "false"])
        .args(args)
        .env("RUST_LOG", "off")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .process_group(0);

    let start = Instant::now();
    let mut child = command.spawn().unwrap();
    loop {
        if child.try_wait().unwrap().is_some() {
            break;
        }
        if start.elapsed() >= watchdog {
            let _ = killpg(Pid::from_raw(child.id() as i32), Signal::SIGKILL);
            let _ = child.kill();
            let output = child.wait_with_output().unwrap();
            panic!(
                "portfolio timed out after {:?} (possible IPC hang)\nstdout:\n{}\nstderr:\n{}",
                watchdog,
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr),
            );
        }
        thread::sleep(Duration::from_millis(20));
    }

    let output = child.wait_with_output().unwrap();
    (
        output.status.success(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

#[test]
fn portfolio_proves_safe_with_cert() {
    let dir = tempfile::tempdir().unwrap();
    let cert = dir.path().join("safe.cert");
    let (ok, stdout, stderr) = run_portfolio(
        SAFE_COUNTER,
        &[
            "--cert",
            cert.to_str().unwrap(),
            "portfolio",
            "--time-limit",
            "15",
        ],
        Duration::from_secs(25),
    );
    assert!(ok, "stdout:\n{stdout}\nstderr:\n{stderr}");
    assert_eq!(stdout.trim(), "P0: UNSAT", "stderr:\n{stderr}");
    assert!(
        fs::metadata(&cert).is_ok_and(|m| m.len() > 0),
        "expected non-empty proof certificate at {}",
        cert.display()
    );
}

#[test]
fn portfolio_refutes_unsafe_with_cert() {
    let dir = tempfile::tempdir().unwrap();
    let cert = dir.path().join("unsafe.cex");
    let (ok, stdout, stderr) = run_portfolio(
        UNSAFE_COUNTER,
        &[
            "--cert",
            cert.to_str().unwrap(),
            "portfolio",
            "--time-limit",
            "15",
        ],
        Duration::from_secs(25),
    );
    assert!(ok, "stdout:\n{stdout}\nstderr:\n{stderr}");
    assert_eq!(stdout.trim(), "P0: SAT(11)", "stderr:\n{stderr}");
    assert!(
        fs::metadata(&cert).is_ok_and(|m| m.len() > 0),
        "expected non-empty counterexample witness at {}",
        cert.display()
    );
}

#[test]
fn portfolio_share_lemma_proves_safe() {
    let (ok, stdout, stderr) = run_portfolio(
        SAFE_COUNTER,
        &["portfolio", "--share-lemma", "--time-limit", "15"],
        Duration::from_secs(25),
    );
    assert!(ok, "stdout:\n{stdout}\nstderr:\n{stderr}");
    assert_eq!(stdout.trim(), "P0: UNSAT", "stderr:\n{stderr}");
}

#[test]
fn portfolio_timeout_with_cert_returns_unknown_without_panic() {
    let dir = tempfile::tempdir().unwrap();
    let cert = dir.path().join("timeout.cert");
    let (ok, stdout, stderr) = run_portfolio(
        TIMEOUT_COUNTER,
        &[
            "--cert",
            cert.to_str().unwrap(),
            "portfolio",
            "--time-limit",
            "1",
        ],
        Duration::from_secs(15),
    );
    assert!(ok, "stdout:\n{stdout}\nstderr:\n{stderr}");
    // The last completed depth depends on how far workers got before timeout.
    assert!(
        regex::Regex::new(r"^P0: UNKNOWN(\([0-9]+\))?$")
            .unwrap()
            .is_match(stdout.trim()),
        "stdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        !cert.exists(),
        "certificate file should not be written when result is UNKNOWN"
    );
}

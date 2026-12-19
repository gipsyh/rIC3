mod it;

use it::check;
use std::path::Path;

#[test]
fn counter_is_sat() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    for (file, expected) in [
        ("counter.aig", "P4: SAT(64)"),
        ("counter.btor", "P4: SAT(128)"),
    ] {
        let model = root.join("examples/counter").join(file);
        for engine in ["ic3", "bmc"] {
            check(&model, &[engine, "--prop", "4"], expected, true);
        }
    }
}

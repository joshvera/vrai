// Red checkout only. Each extra iteration calls the same selected site,
// then fails a later guard. Both original states still reach the sink.
#[test]
fn duplicate() {
    let source = CHOICES.replace(
        "0..=1 {\n            let y = bump(0u8);\n            State { i: i,",
        "0..=2 {\n            let y = bump(0u8);\n            require i > 0;\n            State { i: i - 1,",
    );
    choices(&source, "direct");
}

#[test]
fn trailing() {
    let source = CHOICES.replace(
        "0..=1 {\n            require ready();",
        "0..=2 {\n            require ready();\n            require i < 2;",
    );
    choices(&source, "guarded");
}

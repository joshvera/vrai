// Use the same locked BLAKE3 crate without another Cargo build.
fn main() -> std::io::Result<()> {
    for file in std::env::args_os().skip(1) {
        println!("{}", blake3::hash(&std::fs::read(file)?));
    }
    Ok(())
}

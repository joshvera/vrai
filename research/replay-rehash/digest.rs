use std::io;

fn main() -> io::Result<()> {
    let mut hash = blake3::Hasher::new();
    io::copy(&mut io::stdin().lock(), &mut hash)?;
    println!("{}", hash.finalize());
    Ok(())
}

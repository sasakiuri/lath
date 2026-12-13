//! Public integration fixture. No caller-supplied code or worker command.
use lath_preview::{
    definition::Definition,
    worker::{Worker, WorkerError},
};
use std::time::Duration;

fn main() -> Result<(), WorkerError> {
    let first = Definition::parse("define twiceReal(x : ℝ) = 2 * x").unwrap();
    let changed = Definition::parse("define twiceReal(x : ℝ) = x + 1").unwrap();
    let mut worker = Worker::start(Duration::from_secs(90))?;
    let before = worker.verify(&first)?;
    let previous = worker.cancellation();
    worker.close();

    let mut replacement = Worker::start(Duration::from_secs(90))?;
    previous.cancel();
    let after = replacement.verify(&changed)?;
    let replay = replacement.verify(&first)?;
    println!(
        "{}",
        serde_json::to_string(&[before, after, replay]).unwrap()
    );
    Ok(())
}

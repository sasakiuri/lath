#[path = "common/requests.rs"]
mod requests;

use lath_preview::completion;

fn main() -> std::io::Result<()> {
    requests::run(completion::inspect, completion::verify)
}

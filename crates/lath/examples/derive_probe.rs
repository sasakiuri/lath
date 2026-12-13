#[path = "common/requests.rs"]
mod requests;

use lath_preview::derive;

fn main() -> std::io::Result<()> {
    requests::run(derive::compile, derive::verify)
}

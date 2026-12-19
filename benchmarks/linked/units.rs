#[cfg(not(feature = "distribution"))]
pub(crate) fn project_units(
    links: &Value,
    views: crate::modules::Linked,
) -> Option<Vec<crate::paper::Unit>> {
    format::units(links, views).ok()
}

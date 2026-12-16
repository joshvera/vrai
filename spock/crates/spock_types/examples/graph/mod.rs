use serde_json::Value;

// Surface.Json.decodeParam reads a spanned `name`. Keep the complete 0.18 parser tree
// and supply that field only for the old representable shape, including in imported
// files and rewritten trees. Never invent a binder for a destructuring pattern.
pub(super) fn add_closure_names(value: &mut Value) {
    match value {
        Value::Object(obj) => {
            if let Some(closure) = obj.get_mut("Closure")
                && closure["ret"].is_null()
                && let Some(params) = closure.get_mut("params").and_then(Value::as_array_mut)
            {
                for p in params {
                    if !p["ty"].is_null()
                        && let Some(segments) =
                            p.pointer("/pattern/kind/Path/segments").and_then(Value::as_array)
                        && let [name] = segments.as_slice()
                    {
                        p["name"] = name.clone();
                    }
                }
            }
            obj.values_mut().for_each(add_closure_names);
        }
        Value::Array(xs) => xs.iter_mut().for_each(add_closure_names),
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn surface_closure_names_are_spanned_and_only_for_typed_identifiers() {
        let e = spock_syntax::parse_expr("fn(x: Int, (a, b): (Int, Int), z) { x }").unwrap();
        let mut tree = json!(e);
        add_closure_names(&mut tree);
        let ps = &tree["kind"]["Closure"]["params"];
        assert_eq!(ps[0]["name"]["text"], "x");
        assert_eq!(ps[0]["name"], ps[0]["pattern"]["kind"]["Path"]["segments"][0]);
        assert!(ps[1].get("name").is_none());
        assert!(ps[2].get("name").is_none());
    }
}

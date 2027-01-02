//! Present a checked single-file counterexample without running the contract.
use serde_json::Value;

// The values profile stores the evaluated expectation in the witness, but
// does not repeat the formula in the claim. Reuse the unique, named span
// selected by bad_result so the formula and its underline cannot disagree.
fn post_at(spec: &str, span: &Value) -> Option<Value> {
    let start = super::offset(span)?;
    let end = usize::try_from(span.get("endOffset")?.as_u64()?).ok()?;
    serde_json::from_str(spec.get(start..end)?).ok()
}

pub(super) fn witness(claim: &Value, file: &super::File) -> Option<Value> {
    if claim["verdict"] != "refuted" {
        return None;
    }
    let observed = claim.get("witness")?;
    observed.get("args")?.as_array()?;
    let result = observed.get("completion")?.as_object()?;
    if result.len() != 1 || !(result.contains_key("return") || result.contains_key("throw")) {
        return None;
    }

    // values records the expected completion in the witness. BigInt checks
    // keep the ticket format intact and report it next to the witness.
    let expected = observed.get("expected").unwrap_or(&claim["expected"]);
    let mut issue = super::bad_result(file, claim, claim, expected)?;
    if issue["post"].is_null()
        && let Some(post) = post_at(&file.2, &issue["related"])
    {
        issue["post"] = post;
    }

    // Descent compares polynomial(input) = scale * actual. Neither side is an
    // expected return value. Preserve both BigInts verbatim, without division.
    if let (Some(lhs), Some(rhs)) = (observed["lhs"].as_str(), observed["rhs"].as_str())
        && issue["post"]["scale"].is_string()
    {
        issue["lhs"] = Value::from(lhs);
        issue["rhs"] = Value::from(rhs);
    }
    Some(issue)
}

#[cfg(test)]
mod tests {
    use super::witness;
    use serde_json::json;

    #[test]
    fn package_verify_keeps_symbolic_post_and_observed_exception() {
        let post = json!({"return":["if",["ne","$x","0n"],["truncDiv","1n","$x"],"0n"]});
        let file = (
            "divide.mjs".into(),
            "function f(x){return 1n / x;}".into(),
            json!({"functions":[{"name":"f","pre":true,"post":post}]}).to_string(),
        );
        let mut claim = json!({
            "name":"f","offset":0,"post":post,"verdict":"refuted",
            "witness":{"args":["0n"],"completion":{"throw":"RangeError"}}
        });
        let issue = witness(&claim, &file).unwrap();
        assert_eq!(issue["inputs"], json!(["0n"]));
        assert_eq!(issue["actual"], json!({"throw":"RangeError"}));
        assert!(issue["expected"].is_null());
        assert_eq!(issue["post"], post);
        assert_eq!(issue["returnedExpression"], true);
        assert_eq!(issue["related"]["origin"], "contract");

        claim["expected"] = json!({"return":"0n"});
        let issue = witness(&claim, &file).unwrap();
        assert_eq!(issue["expected"], json!({"return":"0n"}));
        assert_eq!(issue["post"], post);
    }

    #[test]
    fn package_values_preserves_bits_and_selects_the_right_contract() {
        let file = (
            "sign.mjs".into(),
            "function sign(x){return x === 0 ? 0 : x;}".into(),
            r#"{"functions":[
                {"name":"other","pre":true,"post":{"return":false}},
                {"name":"sign","pre":true,"post":{"return":"$x"}}]}"#
                .into(),
        );
        let negative = json!({"bits":"8000000000000000"});
        let claim = json!({
            "name":"sign","offset":0,"verdict":"refuted",
            "witness":{"args":[negative],"completion":{"return":{"bits":"0000000000000000"}},
                       "expected":{"return":negative}}
        });
        let issue = witness(&claim, &file).unwrap();
        assert_eq!(issue["expected"]["return"], negative);
        assert_eq!(issue["actual"], claim["witness"]["completion"]);
        assert_eq!(issue["post"], json!({"return":"$x"}));
        assert_eq!(issue["returnedExpression"], true);
        assert_eq!(issue["primary"]["offset"], file.1.find("x ===").unwrap());
    }

    #[test]
    fn package_descent_does_not_confuse_scaled_sides_with_returns() {
        let post = json!({"square":"0n","linear":"5n","constant":"5n","scale":"3n"});
        let file = (
            "stride.mjs".into(),
            "export function stride(x){return x === 2n ? 5n : x + stride(x - 3n);}".into(),
            json!({"functions":[{"name":"stride","pre":{"base":"2n","stride":"3n"},"post":post}]})
                .to_string(),
        );
        let claim = json!({
            "name":"stride","offset":0,"post":post,"verdict":"refuted",
            "witness":{"args":["8n"],"completion":{"return":"18n"},"lhs":"45n","rhs":"54n"}
        });
        let issue = witness(&claim, &file).unwrap();
        assert_eq!(issue["actual"]["return"], "18n");
        assert!(issue["expected"].is_null());
        assert_eq!(issue["post"], post);
        assert_eq!(issue["lhs"], "45n");
        assert_eq!(issue["rhs"], "54n");
    }

    #[test]
    fn package_values_keeps_utf16_and_type_error_when_span_is_unavailable() {
        let file = (
            "a.js".into(),
            "function f(x){return x;}".into(),
            "{}".into(),
        );
        let claim = json!({
            "name":"f","offset":0,"verdict":"refuted",
            "witness":{"args":[{"utf16":[55357]}],"completion":{"return":{"utf16":[55357]}},
                       "expected":{"throw":"TypeError"}}
        });
        let issue = witness(&claim, &file).unwrap();
        assert_eq!(issue["actual"], claim["witness"]["completion"]);
        assert_eq!(issue["expected"], claim["witness"]["expected"]);
        assert!(issue["related"].is_null());
        assert!(issue["post"].is_null());
    }

    #[test]
    fn package_single_does_not_turn_a_blocked_lookup_into_a_refutation() {
        let file = (
            "a.js".into(),
            "function f(x){return x[0];}".into(),
            "{}".into(),
        );
        let claim = json!({
            "name":"f","offset":0,"verdict":"unknown",
            "witness":{"args":[false],"completion":{"lookup":"0"},"expected":{"return":"undefined"}}
        });
        assert!(witness(&claim, &file).is_none());
    }
}

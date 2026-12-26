import DescentCertificate

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace JsProof.Descent.ContractTests

private def source := include_str "../examples/sum.mjs"
private def valid := include_str "../examples/sum.descent.json"
private def invalid := include_str "../examples/sum.bad.descent.json"

private def candidate : Program :=
  ⟨"f", "n", 0, false, 0, 0, 0, ⟨1,1,0,2⟩⟩

theorem exactly_bound : Bound "sum.mjs" source valid candidate :=
  ⟨by rfl, by rfl, by rfl, by decide, by rfl⟩

theorem does_not_bind_wrong_post : ¬ Bound "sum.mjs" source invalid candidate := by
  intro bound
  have bad : (0 : Int) = 1 := congrArg (fun result => match result with
    | .ok e => e.post.square
    | .error _ => -1) bound.specified
  contradiction

private def diagnostic (s text : String) : String :=
  match frontend "sum.mjs" s text with
  | .error d => d.code
  | .ok p => if (ticket p).proved then "proved" else "refuted"

example : diagnostic source valid = "proved" := by rfl
example : diagnostic source invalid = "refuted" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"-2n\",\"linear\":\"-2n\",\"constant\":\"0n\",\"scale\":\"-4n\"}}]}" = "proved" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"\\u0073cale\":\"2n\"}}]}" = "proved" := by rfl

example : diagnostic "function f(n){return n===0n?0n:n*f(n-1n);}" valid =
    "unsupported-descent" := by rfl
example : diagnostic "function f(n){return n===0n?0n:n-f(n-1n);}" valid =
    "unsupported-descent" := by rfl
example : diagnostic "function f(n){return n===0n?0n:n+f(n-1n);} 1;" valid =
    "unsupported-descent" := by rfl

-- Mismatched file, name, domain, type, duplicate or extra keys and bad BigInts.
example : diagnostic source "{\"schema\":\"js-lean.contract/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"2n\"}}]}" =
    "invalid-contract" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"script\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"2n\"}}]}" =
    "invalid-contract" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"Sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"2n\"}}]}" =
    "module-mismatch" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[]}" =
    "invalid-contract" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"2n\"}},{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"2n\"}}]}" =
    "invalid-contract" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"g\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"2n\"}}]}" =
    "missing-contract" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"number\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"2n\"}}]}" =
    "invalid-contract" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"x\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"2n\"}}]}" =
    "argument-mismatch" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\",\"x\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"2n\"}}]}" =
    "invalid-contract" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"1n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"2n\"}}]}" =
    "precondition-mismatch" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"2n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"2n\"}}]}" =
    "precondition-mismatch" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"0n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"2n\"}}]}" =
    "invalid-contract" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"-1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"2n\"}}]}" =
    "invalid-contract" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"-1n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"2n\"}}]}" =
    "invalid-contract" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"00n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"2n\"}}]}" =
    "invalid-contract" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"0n\"}}]}" =
    "invalid-contract" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"-0n\"}}]}" =
    "invalid-contract" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"01n\"}}]}" =
    "invalid-contract" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"1\"}}]}" =
    "invalid-contract" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":2}}]}" =
    "invalid-contract" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"+1n\",\"constant\":\"0n\",\"scale\":\"2n\"}}]}" =
    "invalid-contract" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"2n\",\"something\":\"unrelated\"}}]}" =
    "invalid-contract" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"constant\":\"0n\",\"scale\":\"2n\"}}]}" =
    "invalid-contract" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"2n\"}}]} false" =
    "invalid-contract" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"\\u0073cale\":\"2n\",\"scale\":\"2n\"}}]}" =
    "duplicate-key" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{},\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"2n\"}}]}" =
    "duplicate-key" := by rfl
example : diagnostic source "{\"schema\":\"js-lean.descent/1\",\"schema\":\"js-lean.descent/1\",\"module\":\"sum.mjs\",\"mode\":\"strict-module\",\"functions\":[{\"name\":\"f\",\"args\":{\"n\":\"bigint\"},\"pre\":{\"base\":\"0n\",\"stride\":\"1n\"},\"post\":{\"square\":\"1n\",\"linear\":\"1n\",\"constant\":\"0n\",\"scale\":\"2n\"}}]}" =
    "duplicate-key" := by rfl
end JsProof.Descent.ContractTests

#print axioms JsProof.Descent.ContractTests.exactly_bound
#print axioms JsProof.Descent.ContractTests.does_not_bind_wrong_post
#print axioms JsProof.Descent.Bound.unique
#print axioms JsProof.Descent.source_claims
#print axioms JsProof.Descent.FromSource.file_result

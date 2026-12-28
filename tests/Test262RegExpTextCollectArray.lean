import Test262RegExpTextCollect
import Lean.Elab.Term
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpTextCollect.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

private abbrev Snapshot := RegExpTextScan.Tokens × Program × List Cuts.Delta

-- Proposals are untrusted. Each theorem below independently checks
-- the source literal, parsed AST and each operation's complete output.
elab "arrayObservationsArray%" src:ident : term => do
  let id ← Lean.realizeGlobalConstNoOverload src
  let .defnInfo info ← Lean.getConstInfo id | throwError "expected a source definition"
  let .lit (.strVal s) := info.value | throwError "expected a string literal"
  let .ok ts := lexAll s | throwError "unsupported text tokens"
  let some p := parse ts | throwError "unsupported body"
  let some ds := Cuts.plan p | throwError "unsupported call"
  return Lean.toExpr (ts,p,ds)

private theorem via {s : String} {ok : Bool} (x : Snapshot)
    (lexed : lexAll s = .ok x.1) (body : parse x.1 = some x.2.1)
    (a : Cuts.Part x.2.1 x.2.2 0 .collect) (b : Cuts.Part x.2.1 x.2.2 0 .first)
    (c : Cuts.Part x.2.1 x.2.2 0 .second) (d : Cuts.Part x.2.1 x.2.2 0 .join)
    (e : Cuts.Last x.2.1 x.2.2 0)
    (f : Cuts.Part x.2.1 x.2.2 1 .collect) (g : Cuts.Part x.2.1 x.2.2 1 .first)
    (h : Cuts.Part x.2.1 x.2.2 1 .second) (i : Cuts.Part x.2.1 x.2.2 1 .join)
    (j : Cuts.Last x.2.1 x.2.2 1)
    (tail : Cuts.Pending x.2.1 x.2.2 2 ok) : checked s = some ok := by
  have result := Cuts.checked (Cuts.resume a b c d e (Cuts.resume f g h i j tail))
  rw [checked,lexed]
  dsimp only
  rw [body]
  exact congrArg some result

private def source_array_mapped := r#"const sample = 'a𠀀b';
function survey(rule) {
  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));
  const pieces = all.map(v => v[0]);
  const starts = all.map(item => item.index);
  return pieces.concat(starts);
}
assert.sameValue(assert.compareArray(survey(/\p{Script=Han}/gu), ["𠀀",1]), undefined);
const tail = 'A\u{20000}B\u{10000}';
assert.sameValue(assert.compareArray(Array.from(tail.matchAll(/\P{ASCII}/gv), part => part[0]), ["𠀀","𐀀"]), undefined, "non-ASCII");"#
private def proposal_array_mapped : Snapshot := arrayObservationsArray% source_array_mapped
theorem array_mapped : checked source_array_mapped = some true := by
  apply via proposal_array_mapped
  all_goals first | unfold Cuts.Part | unfold Cuts.Last | unfold Cuts.Pending | skip
  all_goals kernel_rfl

private def source_array_pair := r#"const sample = 'a𠀀b';
function survey(rule) {
  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));
  const pieces = all.map(v => v[0]);
  const starts = all.map(item => item.index);
  return pieces.concat(starts);
}
assert.sameValue(assert.compareArray(survey(/./gv), ["a","𠀀","b",0,1,3]), undefined);
assert.sameValue(survey(/x/g).length, 0);"#
private def proposal_array_pair : Snapshot := arrayObservationsArray% source_array_pair
theorem array_pair : checked source_array_pair = some true := by
  apply via proposal_array_pair
  all_goals first | unfold Cuts.Part | unfold Cuts.Last | unfold Cuts.Pending | skip
  all_goals kernel_rfl

private def source_array_reverse := r#"const sample = 'a𠀀b';
function survey(rule) {
  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));
  const pieces = all.map(v => v.index);
  const starts = all.map(item => item[0]);
  return pieces.concat(starts);
}
assert.sameValue(assert.compareArray(survey(/[a𠀀]/gv), [0,1,"a","𠀀"]), undefined);"#
private def proposal_array_reverse : Snapshot := arrayObservationsArray% source_array_reverse
theorem array_reverse : checked source_array_reverse = some true := by
  apply via proposal_array_reverse
  all_goals first | unfold Cuts.Part | unfold Cuts.Last | unfold Cuts.Pending | skip
  all_goals kernel_rfl

end JsProof.Test262.RegExpTextCollect.Controls

#print axioms JsProof.Test262.RegExpTextCollect.Controls.array_mapped
#print axioms JsProof.Test262.RegExpTextCollect.Controls.array_pair
#print axioms JsProof.Test262.RegExpTextCollect.Controls.array_reverse

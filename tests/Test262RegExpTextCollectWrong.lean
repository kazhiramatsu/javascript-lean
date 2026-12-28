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
elab "arrayObservationsWrong%" src:ident : term => do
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

private def source_wrong_position := r#"const sample = 'a𠀀b';
function survey(rule) {
  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));
  const pieces = all.map(v => v[0]);
  const starts = all.map(item => item.index);
  return pieces.concat(starts);
}
assert.sameValue(assert.compareArray(survey(/./gu), ["a","𠀀","b",0,1,2]), undefined);"#
private def proposal_wrong_position : Snapshot := arrayObservationsWrong% source_wrong_position
theorem wrong_position : checked source_wrong_position = some false := by
  apply via proposal_wrong_position
  all_goals first | unfold Cuts.Part | unfold Cuts.Last | unfold Cuts.Pending | skip
  all_goals kernel_rfl

private def source_wrong_units := r#"const sample = 'a𠀀b';
function survey(rule) {
  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));
  const pieces = all.map(v => v[0]);
  const starts = all.map(item => item.index);
  return pieces.concat(starts);
}
assert.sameValue(survey(/(?:)/g).length, 8);"#
private def proposal_wrong_units : Snapshot := arrayObservationsWrong% source_wrong_units
theorem wrong_units : checked source_wrong_units = some false := by
  apply via proposal_wrong_units
  all_goals first | unfold Cuts.Part | unfold Cuts.Last | unfold Cuts.Pending | skip
  all_goals kernel_rfl

private def source_wrong_empty := r#"const sample = 'a𠀀b';
function survey(rule) {
  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));
  const pieces = all.map(v => v[0]);
  const starts = all.map(item => item.index);
  return pieces.concat(starts);
}
assert.sameValue(survey(/(?:)/gv).length, 10);"#
private def proposal_wrong_empty : Snapshot := arrayObservationsWrong% source_wrong_empty
theorem wrong_empty : checked source_wrong_empty = some false := by
  apply via proposal_wrong_empty
  all_goals first | unfold Cuts.Part | unfold Cuts.Last | unfold Cuts.Pending | skip
  all_goals kernel_rfl

private def source_wrong_mapped := r#"const sample = 'a𠀀b';
function survey(rule) {
  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));
  const pieces = all.map(v => v[0]);
  const starts = all.map(item => item.index);
  return pieces.concat(starts);
}
assert.sameValue(assert.compareArray(survey(/\p{Script=Han}/gu), ["𠀀",1]), undefined);
const tail = 'A\u{20000}B\u{10000}';
assert.sameValue(assert.compareArray(Array.from(tail.matchAll(/\P{ASCII}/gv), part => part[0]), ["A","B"]), undefined, "non-ASCII");"#
private def proposal_wrong_mapped : Snapshot := arrayObservationsWrong% source_wrong_mapped
theorem wrong_mapped : checked source_wrong_mapped = some false := by
  apply via proposal_wrong_mapped
  all_goals first | unfold Cuts.Part | unfold Cuts.Last | unfold Cuts.Pending | skip
  all_goals kernel_rfl

private def source_wrong_order := r#"const sample = 'a𠀀b';
function survey(rule) {
  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));
  const pieces = all.map(v => v[0]);
  const starts = all.map(item => item.index);
  return pieces.concat(starts);
}
assert.sameValue(assert.compareArray(survey(/a/g), [0,"a"]), undefined);"#
private def proposal_wrong_order : Snapshot := arrayObservationsWrong% source_wrong_order
theorem wrong_order : checked source_wrong_order = some false := by
  apply via proposal_wrong_order
  all_goals first | unfold Cuts.Part | unfold Cuts.Last | unfold Cuts.Pending | skip
  all_goals kernel_rfl

private def source_wrong_lengths := r#"const sample = 'a𠀀b';
function survey(rule) {
  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));
  const pieces = all.map(v => v[0]);
  const starts = all.map(item => item.index);
  return pieces.concat(starts);
}
assert.sameValue(survey(/./gv).length, 3);"#
private def proposal_wrong_lengths : Snapshot := arrayObservationsWrong% source_wrong_lengths
theorem wrong_lengths : checked source_wrong_lengths = some false := by
  apply via proposal_wrong_lengths
  all_goals first | unfold Cuts.Part | unfold Cuts.Last | unfold Cuts.Pending | skip
  all_goals kernel_rfl

end JsProof.Test262.RegExpTextCollect.Controls

#print axioms JsProof.Test262.RegExpTextCollect.Controls.wrong_position
#print axioms JsProof.Test262.RegExpTextCollect.Controls.wrong_units
#print axioms JsProof.Test262.RegExpTextCollect.Controls.wrong_empty
#print axioms JsProof.Test262.RegExpTextCollect.Controls.wrong_mapped
#print axioms JsProof.Test262.RegExpTextCollect.Controls.wrong_order
#print axioms JsProof.Test262.RegExpTextCollect.Controls.wrong_lengths

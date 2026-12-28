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
elab "arrayObservationsZero%" src:ident : term => do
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

private def source_zero_units := r#"const sample = 'a𠀀b';
function survey(rule) {
  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));
  const pieces = all.map(v => v[0]);
  const starts = all.map(item => item.index);
  return pieces.concat(starts);
}
assert.sameValue(assert.compareArray(survey(/(?:)/g), ["","","","","",0,1,2,3,4]), undefined);"#
private def proposal_zero_units : Snapshot := arrayObservationsZero% source_zero_units
theorem zero_units : checked source_zero_units = some true := by
  apply via proposal_zero_units
  all_goals first | unfold Cuts.Part | unfold Cuts.Last | unfold Cuts.Pending | skip
  all_goals kernel_rfl

private def source_zero_unicode := r#"const sample = 'a𠀀b';
function survey(rule) {
  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));
  const pieces = all.map(v => v[0]);
  const starts = all.map(item => item.index);
  return pieces.concat(starts);
}
assert.sameValue(assert.compareArray(survey(/(?:)/gu), ["","","","",0,1,3,4]), undefined);"#
private def proposal_zero_unicode : Snapshot := arrayObservationsZero% source_zero_unicode
theorem zero_unicode : checked source_zero_unicode = some true := by
  apply via proposal_zero_unicode
  all_goals first | unfold Cuts.Part | unfold Cuts.Last | unfold Cuts.Pending | skip
  all_goals kernel_rfl

private def source_zero_sets := r#"const sample = 'a𠀀b';
function survey(rule) {
  const all = Array.from(RegExp.prototype[Symbol.matchAll].call(rule, sample));
  const pieces = all.map(v => v[0]);
  const starts = all.map(item => item.index);
  return pieces.concat(starts);
}
assert.sameValue(assert.compareArray(survey(/(?:)/gv), ["","","","",0,1,3,4]), undefined);"#
private def proposal_zero_sets : Snapshot := arrayObservationsZero% source_zero_sets
theorem zero_sets : checked source_zero_sets = some true := by
  apply via proposal_zero_sets
  all_goals first | unfold Cuts.Part | unfold Cuts.Last | unfold Cuts.Pending | skip
  all_goals kernel_rfl

end JsProof.Test262.RegExpTextCollect.Controls

#print axioms JsProof.Test262.RegExpTextCollect.Controls.zero_units
#print axioms JsProof.Test262.RegExpTextCollect.Controls.zero_unicode
#print axioms JsProof.Test262.RegExpTextCollect.Controls.zero_sets

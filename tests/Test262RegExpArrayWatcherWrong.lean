import Test262RegExpArrayWatcher
import Test262Reflexivity
import Lean.Elab.Term

/-! Split the closed kernel checks at the lexical, grammar and
execution boundaries. No script result is trusted. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000

namespace JsProof.Test262.RegExpArrayWatcher.Wrong

private def checked (s : String) : Option Bool :=
  match lexAll s with
  | .ok ts => (parse ts).map check
  | .error _ => none

private abbrev Snapshot := String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × Option Program

elab "arrayWatcherControlWrong%" src:ident : term => do
  let id ← Lean.realizeGlobalConstNoOverload src
  let .defnInfo info ← Lean.getConstInfo id | throwError "expected a source definition"
  let .lit (.strVal s) := info.value | throwError "expected a string literal"
  let .ok ts := lexAll s | throwError "unsupported tokens"
  let (a,b) := ArrayScan.chunks s
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,ts,parse ts))

private theorem via {s : String} {ok : Option Bool} (x : Snapshot)
    (chunks : ArrayScan.chunks s = (x.1,x.2.1))
    (bind : s = x.1 ++ x.2.1)
    (start : RegExpArrowScan.first x.1 = x.2.2.1)
    (tail : RegExpArrowScan.second x.1 x.2.1 = x.2.2.2.1)
    (joined : RegExpArrowScan.combine x.2.2.1 x.2.2.2.1 = .ok x.2.2.2.2.1)
    (body : parse x.2.2.2.2.1 = x.2.2.2.2.2)
    (evaluated : x.2.2.2.2.2.map check = ok) : checked s = ok := by
  have lexed : lexAll s = .ok x.2.2.2.2.1 := by
    unfold lexAll RegExpArrowScan.lexAll
    rw [chunks]
    exact RegExpArrowScan.lex_stages bind start tail joined
  rw [checked,lexed]
  dsimp only
  rw [body]
  exact evaluated

private def source_inherited := r#"var seen = false;
function change(x) { seen = true; }
function show(y) { return "go"; }
Object.defineProperty(Array.prototype, 0, {get: show, set: change});
assert.sameValue(seen, false);
var list = "lmn".match(/./g);
assert.sameValue(seen, false);
assert.sameValue(list.length, 3);
assert.sameValue(list[0], "go");
assert.sameValue(list[1], "m");
assert.sameValue(list[2], "n");
var info = Object.getOwnPropertyDescriptor(Array.prototype, 0);
assert.sameValue(info.get, show);
assert.sameValue(info.set, change);
assert.sameValue(info.enumerable, false);
assert.sameValue(info.configurable, false);
assert.sameValue([][0], "go");
assert.sameValue(seen, false);"#
private def proposal_inherited : Snapshot := arrayWatcherControlWrong% source_inherited
theorem inherited : checked source_inherited = some false := by
  apply via proposal_inherited
  all_goals kernel_rfl

private def source_mistaken_set := r#"var seen = false;
function change(x) { seen = true; }
function show(y) { return "go"; }
Object.defineProperty(Array.prototype, 4, {get: show, set: change});
assert.sameValue(seen, false);
var list = "p".match(/./g);
assert.sameValue(seen, true);
assert.sameValue(list.length, 1);
assert.sameValue(list[0], "p");
var info = Object.getOwnPropertyDescriptor(Array.prototype, 4);
assert.sameValue(info.get, show);
assert.sameValue(info.set, change);
assert.sameValue(info.enumerable, false);
assert.sameValue(info.configurable, false);
assert.sameValue([][4], "go");
assert.sameValue(seen, false);"#
private def proposal_mistaken_set : Snapshot := arrayWatcherControlWrong% source_mistaken_set
theorem mistaken_set : checked source_mistaken_set = some false := by
  apply via proposal_mistaken_set
  all_goals kernel_rfl

private def source_attributes := r#"var seen = false;
function change(x) { seen = true; }
function show(y) { return "index"; }
Object.defineProperty(Array.prototype, 2, {get: show, set: change});
assert.sameValue(seen, false);
var list = "YUv".match(/./g);
assert.sameValue(seen, false);
assert.sameValue(list.length, 3);
assert.sameValue(list[0], "Y");
assert.sameValue(list[1], "U");
assert.sameValue(list[2], "v");
var info = Object.getOwnPropertyDescriptor(Array.prototype, 2);
assert.sameValue(info.get, show);
assert.sameValue(info.set, change);
assert.sameValue(info.enumerable, true);
assert.sameValue(info.configurable, false);
assert.sameValue([][2], "index");
assert.sameValue(seen, false);"#
private def proposal_attributes : Snapshot := arrayWatcherControlWrong% source_attributes
theorem attributes : checked source_attributes = some false := by
  apply via proposal_attributes
  all_goals kernel_rfl

#print axioms JsProof.Test262.RegExpArrayWatcher.Wrong.inherited
#print axioms JsProof.Test262.RegExpArrayWatcher.Wrong.mistaken_set
#print axioms JsProof.Test262.RegExpArrayWatcher.Wrong.attributes

end JsProof.Test262.RegExpArrayWatcher.Wrong

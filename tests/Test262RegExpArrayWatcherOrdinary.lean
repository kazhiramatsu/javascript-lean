import Test262RegExpArrayWatcher
import Test262Reflexivity
import Lean.Elab.Term

/-! Split the closed kernel checks at the lexical, grammar and
execution boundaries. No script result is trusted. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000

namespace JsProof.Test262.RegExpArrayWatcher.Ordinary

private def checked (s : String) : Option Bool :=
  match lexAll s with
  | .ok ts => (parse ts).map check
  | .error _ => none

private abbrev Snapshot := String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × Option Program

elab "arrayWatcherControlOrdinary%" src:ident : term => do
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

private def source_six_letters := r#"var seen = false;
function change(x) { seen = true; }
function show(y) { return "watch"; }
Object.defineProperty(Array.prototype, 3, {get: show, set: change});
assert.sameValue(seen, false);
var list = "tgStAf".match(/./g);
assert.sameValue(seen, false);
assert.sameValue(list.length, 6);
assert.sameValue(list[0], "t");
assert.sameValue(list[1], "g");
assert.sameValue(list[2], "S");
assert.sameValue(list[3], "t");
assert.sameValue(list[4], "A");
assert.sameValue(list[5], "f");
var info = Object.getOwnPropertyDescriptor(Array.prototype, 3);
assert.sameValue(info.get, show);
assert.sameValue(info.set, change);
assert.sameValue(info.enumerable, false);
assert.sameValue(info.configurable, false);
assert.sameValue([][3], "watch");
assert.sameValue(seen, false);"#
private def proposal_six_letters : Snapshot := arrayWatcherControlOrdinary% source_six_letters
theorem six_letters : checked source_six_letters = some true := by
  apply via proposal_six_letters
  all_goals kernel_rfl

private def source_first := r#"var seen = false;
function change(x) { seen = true; }
function show(y) { return "go"; }
Object.defineProperty(Array.prototype, 0, {get: show, set: change});
assert.sameValue(seen, false);
var list = "lmn".match(/./g);
assert.sameValue(seen, false);
assert.sameValue(list.length, 3);
assert.sameValue(list[0], "l");
assert.sameValue(list[1], "m");
assert.sameValue(list[2], "n");
var info = Object.getOwnPropertyDescriptor(Array.prototype, 0);
assert.sameValue(info.get, show);
assert.sameValue(info.set, change);
assert.sameValue(info.enumerable, false);
assert.sameValue(info.configurable, false);
assert.sameValue([][0], "go");
assert.sameValue(seen, false);"#
private def proposal_first : Snapshot := arrayWatcherControlOrdinary% source_first
theorem first : checked source_first = some true := by
  apply via proposal_first
  all_goals kernel_rfl

private def source_past_end := r#"var seen = false;
function change(x) { seen = true; }
function show(y) { return "go"; }
Object.defineProperty(Array.prototype, 4, {get: show, set: change});
assert.sameValue(seen, false);
var list = "p".match(/./g);
assert.sameValue(seen, false);
assert.sameValue(list.length, 1);
assert.sameValue(list[0], "p");
var info = Object.getOwnPropertyDescriptor(Array.prototype, 4);
assert.sameValue(info.get, show);
assert.sameValue(info.set, change);
assert.sameValue(info.enumerable, false);
assert.sameValue(info.configurable, false);
assert.sameValue([][4], "go");
assert.sameValue(seen, false);"#
private def proposal_past_end : Snapshot := arrayWatcherControlOrdinary% source_past_end
theorem past_end : checked source_past_end = some true := by
  apply via proposal_past_end
  all_goals kernel_rfl

private def source_last_index := r#"var seen = false;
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
assert.sameValue(info.enumerable, false);
assert.sameValue(info.configurable, false);
assert.sameValue([][2], "index");
assert.sameValue(seen, false);"#
private def proposal_last_index : Snapshot := arrayWatcherControlOrdinary% source_last_index
theorem last_index : checked source_last_index = some true := by
  apply via proposal_last_index
  all_goals kernel_rfl

#print axioms JsProof.Test262.RegExpArrayWatcher.Ordinary.six_letters
#print axioms JsProof.Test262.RegExpArrayWatcher.Ordinary.first
#print axioms JsProof.Test262.RegExpArrayWatcher.Ordinary.past_end
#print axioms JsProof.Test262.RegExpArrayWatcher.Ordinary.last_index

end JsProof.Test262.RegExpArrayWatcher.Ordinary

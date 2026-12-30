import Test262RegExpArrayWatcher
import Test262Reflexivity
import Lean.Elab.Term

/-! Split the closed kernel checks at the lexical, grammar and
execution boundaries. No script result is trusted. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000

namespace JsProof.Test262.RegExpArrayWatcher.Boundary

private def checked (s : String) : Option Bool :=
  match lexAll s with
  | .ok ts => (parse ts).map check
  | .error _ => none

private abbrev Snapshot := String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Option Lex.Tokens

elab "arrayWatcherControlBoundary%" src:ident : term => do
  let id ← Lean.realizeGlobalConstNoOverload src
  let .defnInfo info ← Lean.getConstInfo id | throwError "expected a source definition"
  let .lit (.strVal s) := info.value | throwError "expected a string literal"
  let ts := match lexAll s with | .ok ts => some ts | .error _ => none
  let (a,b) := ArrayScan.chunks s
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,ts))

private theorem via {s : String} (x : Snapshot)
    (chunks : ArrayScan.chunks s = (x.1,x.2.1))
    (bind : s = x.1 ++ x.2.1)
    (start : RegExpArrowScan.first x.1 = x.2.2.1)
    (tail : RegExpArrowScan.second x.1 x.2.1 = x.2.2.2.1)
    (joined : (match RegExpArrowScan.combine x.2.2.1 x.2.2.2.1 with
        | .ok ts => some ts | .error _ => none) = x.2.2.2.2)
    (body : x.2.2.2.2.bind parse = none) : checked s = none := by
  rw [checked]
  unfold lexAll RegExpArrowScan.lexAll
  rw [chunks]
  dsimp only
  rw [RegExpArrowScan.lexCut,ite_eq_left bind,start,tail]
  rw [← joined] at body
  cases choice : RegExpArrowScan.combine x.2.2.1 x.2.2.2.1 with
  | error => rfl
  | ok ts =>
    rw [choice] at body
    change parse ts = none at body
    dsimp only
    rw [body]
    rfl

private def source_excluded_shadow := r#"var seen = false;
function change(seen) { seen = true; }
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
private def proposal_excluded_shadow : Snapshot := arrayWatcherControlBoundary% source_excluded_shadow
theorem excluded_shadow : checked source_excluded_shadow = none := by
  apply via proposal_excluded_shadow
  all_goals kernel_rfl

private def source_excluded_duplicate := r#"var seen = false;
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
var list = Object.getOwnPropertyDescriptor(Array.prototype, 0);
assert.sameValue(list.get, show);
assert.sameValue(list.set, change);
assert.sameValue(list.enumerable, false);
assert.sameValue(list.configurable, false);
assert.sameValue([][0], "go");
assert.sameValue(seen, false);"#
private def proposal_excluded_duplicate : Snapshot := arrayWatcherControlBoundary% source_excluded_duplicate
theorem excluded_duplicate : checked source_excluded_duplicate = none := by
  apply via proposal_excluded_duplicate
  all_goals kernel_rfl

private def source_excluded_reserved := r#"var seen = false;
function change(x) { seen = true; }
function show(y) { return "go"; }
Object.defineProperty(Array.prototype, 0, {get: show, set: change});
assert.sameValue(seen, false);
var Array = "lmn".match(/./g);
assert.sameValue(seen, false);
assert.sameValue(Array.length, 3);
assert.sameValue(Array[0], "l");
assert.sameValue(Array[1], "m");
assert.sameValue(Array[2], "n");
var info = Object.getOwnPropertyDescriptor(Array.prototype, 0);
assert.sameValue(info.get, show);
assert.sameValue(info.set, change);
assert.sameValue(info.enumerable, false);
assert.sameValue(info.configurable, false);
assert.sameValue([][0], "go");
assert.sameValue(seen, false);"#
private def proposal_excluded_reserved : Snapshot := arrayWatcherControlBoundary% source_excluded_reserved
theorem excluded_reserved : checked source_excluded_reserved = none := by
  apply via proposal_excluded_reserved
  all_goals kernel_rfl

private def source_excluded_restricted := r#"var seen = false;
function change(x) { seen = true; }
function show(y) { return
"go"; }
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
private def proposal_excluded_restricted : Snapshot := arrayWatcherControlBoundary% source_excluded_restricted
theorem excluded_restricted : checked source_excluded_restricted = none := by
  apply via proposal_excluded_restricted
  all_goals kernel_rfl

private def source_excluded_reverse := r#"var seen = false;
function change(x) { seen = true; }
function show(y) { return "go"; }
Object.defineProperty(Array.prototype, 0, {get: change, set: show});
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
private def proposal_excluded_reverse : Snapshot := arrayWatcherControlBoundary% source_excluded_reverse
theorem excluded_reverse : checked source_excluded_reverse = none := by
  apply via proposal_excluded_reverse
  all_goals kernel_rfl

private def source_excluded_changed := r#"var seen = false;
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
assert.sameValue(info.get, change);
assert.sameValue(info.set, change);
assert.sameValue(info.enumerable, false);
assert.sameValue(info.configurable, false);
assert.sameValue([][0], "go");
assert.sameValue(seen, false);"#
private def proposal_excluded_changed : Snapshot := arrayWatcherControlBoundary% source_excluded_changed
theorem excluded_changed : checked source_excluded_changed = none := by
  apply via proposal_excluded_changed
  all_goals kernel_rfl

private def source_excluded_negative := r#"var seen = false;
function change(x) { seen = true; }
function show(y) { return "go"; }
Object.defineProperty(Array.prototype, -1, {get: show, set: change});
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
private def proposal_excluded_negative : Snapshot := arrayWatcherControlBoundary% source_excluded_negative
theorem excluded_negative : checked source_excluded_negative = none := by
  apply via proposal_excluded_negative
  all_goals kernel_rfl

private def source_excluded_nonIndex := r#"var seen = false;
function change(x) { seen = true; }
function show(y) { return "go"; }
Object.defineProperty(Array.prototype, 4294967295, {get: show, set: change});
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
private def proposal_excluded_nonIndex : Snapshot := arrayWatcherControlBoundary% source_excluded_nonIndex
theorem excluded_nonIndex : checked source_excluded_nonIndex = none := by
  apply via proposal_excluded_nonIndex
  all_goals kernel_rfl

private def source_excluded_sticky := r#"var seen = false;
function change(x) { seen = true; }
function show(y) { return "go"; }
Object.defineProperty(Array.prototype, 0, {get: show, set: change});
assert.sameValue(seen, false);
var list = "lmn".match(/./y);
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
private def proposal_excluded_sticky : Snapshot := arrayWatcherControlBoundary% source_excluded_sticky
theorem excluded_sticky : checked source_excluded_sticky = none := by
  apply via proposal_excluded_sticky
  all_goals kernel_rfl

private def source_excluded_inconsistent := r#"var seen = false;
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
assert.sameValue([][1], "go");
assert.sameValue(seen, false);"#
private def proposal_excluded_inconsistent : Snapshot := arrayWatcherControlBoundary% source_excluded_inconsistent
theorem excluded_inconsistent : checked source_excluded_inconsistent = none := by
  apply via proposal_excluded_inconsistent
  all_goals kernel_rfl

private def source_excluded_trailing := r#"var seen = false;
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
assert.sameValue(seen, false); seen=true;"#
private def proposal_excluded_trailing : Snapshot := arrayWatcherControlBoundary% source_excluded_trailing
theorem excluded_trailing : checked source_excluded_trailing = none := by
  apply via proposal_excluded_trailing
  all_goals kernel_rfl

#print axioms JsProof.Test262.RegExpArrayWatcher.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpArrayWatcher.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpArrayWatcher.Boundary.excluded_reserved
#print axioms JsProof.Test262.RegExpArrayWatcher.Boundary.excluded_restricted
#print axioms JsProof.Test262.RegExpArrayWatcher.Boundary.excluded_reverse
#print axioms JsProof.Test262.RegExpArrayWatcher.Boundary.excluded_changed
#print axioms JsProof.Test262.RegExpArrayWatcher.Boundary.excluded_negative
#print axioms JsProof.Test262.RegExpArrayWatcher.Boundary.excluded_nonIndex
#print axioms JsProof.Test262.RegExpArrayWatcher.Boundary.excluded_sticky
#print axioms JsProof.Test262.RegExpArrayWatcher.Boundary.excluded_inconsistent
#print axioms JsProof.Test262.RegExpArrayWatcher.Boundary.excluded_trailing

end JsProof.Test262.RegExpArrayWatcher.Boundary

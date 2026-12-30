import Test262RegExpNamedSeparatorLiteral

/-! Only the newly constructed matcher with the same pattern and the
prescribed sticky flags has the corresponding RegExp internal slot. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1800000
namespace JsProof.Test262.RegExpNamedSeparator
open Objects
open Values (Text Datum)
open StringScripts (World State getter)
open StringFlags (Realm create)
open RegExpTextSeparator (Source)
open RegExpTextSeparator (build ready)
open RegExpMatchAll (Matcher)
open StringMatchIterator (builtinExec)

def slots (x : Source) (p : Literal) (m : Matcher) (i : ObjectId) : Option Literal :=
  if i = m.id ∧ m.pattern = some x.pattern ∧ m.flags = some x.cloneFlags
  then some p else none

def exec (x : Source) (p : Literal) (m : Matcher) :=
  RegExpDynamic.dispatch RegExpNamedSticky.run RegExpSteps.ops (slots x p m) builtinExec

def ops (scope : StringFlags.Scope) (x : Source) (p : Literal) : RegExpSplit.Ops State :=
  ⟨RegExpMatch.operations scope none (build scope x),exec x p,
    RegExpSteps.ops.arrayPrototype,RegExpParts.budget,512⟩

theorem slot (x : Source) (p : Literal) (i : ObjectId) :
    slots x p (ready x i) i = some p := ite_eq_left ⟨rfl,rfl,rfl⟩

theorem sticky_exec (lookup : RegExpExec.Read (exec x p (ready x i)) h i RegExpExec.execKey
    (.normal (.object builtinExec),t)) :
    RegExpExec.Executes (exec x p (ready x i)) h i s out ↔
      RegExpNamedSticky.Executed RegExpSteps.ops p t i s out := by
  rw [← RegExpExec.run_iff,exec,RegExpDynamic.dynamic _ lookup (slot x p i),
    RegExpNamedSticky.run_iff]

end JsProof.Test262.RegExpNamedSeparator

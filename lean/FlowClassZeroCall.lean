import FlowClassZeroHandler

/-! An exec call accepts one text argument and preserves its receiver. Only the saved poison method may throw on an empty argument list. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpZero.ZeroFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpClosures (localVar write Reply unsupported)
open RegExpCursor.CursorFlow (protect protect_effect locked_iff)
open RegExpMatch.AccessFlow (path_effect resolves assign assign_effect assigned)
open RegExpIterator (functionPrototype)
open RegExpExec (zeroKey lastKey execKey)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringMatchIterator (builtinExec)
variable {h t : World} {s : Text} {c : Context} {p : Program}
  {i : ObjectId} {e : Effect} {v : V}

def request (c : Context) (self : V) : List V → OutcomeCode V
  | [.primitive (.text _)] =>
    if self = .object c.id then supply c.plan else .blocked "different exec receiver"
  | _ => .blocked "different exec arguments"

def invoke (c : Context) (fn self : V) (args : List V) : OutcomeCode V :=
  if fn = .object c.fn then request c self args
  else .read fun h =>
    if localVar h poison = some fn then
      if args.isEmpty then raise else .blocked "conversion takes no arguments"
    else StringCalls.ArgumentFlow.applyMethod fn self

theorem invoke_effect (c fn self args h) :
    effect (invoke c fn self args) h = call c h fn self args := by
  delta invoke call
  by_cases own : fn = .object c.fn
  · rw [ite_eq_left own,ite_eq_left own]
    rcases args with _|⟨(_|_|_),(_|_)⟩ <;> try rfl
    all_goals cases ‹Values.Datum› <;> try rfl
    dsimp only [request]
    by_cases yes : self = .object c.id
    · rw [ite_eq_left yes,ite_eq_left yes,supply_effect]
    rw [ite_eq_right yes,ite_eq_right yes]
    rfl
  rw [ite_eq_right own,ite_eq_right own,effect]
  by_cases bad : localVar h poison = some fn
  · rw [ite_eq_left bad,ite_eq_left bad]
    cases args <;> rfl
  rw [ite_eq_right bad,ite_eq_right bad]
  exact StringCalls.ArgumentFlow.apply_effect fn self args h

end JsProof.Test262.RegExpZero.ZeroFlow

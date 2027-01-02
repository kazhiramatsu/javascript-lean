import FlowClassZeroFailure

/-! Use the local getter only for the exact current function identity. A built-in flag accessor uses the literal's flags. -/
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

def getter (c : Context) : Flow.OrdinaryAccess.Dispatcher State Empty Empty :=
  fun fn self args => .read fun h =>
    if localVar h reader = some (.object fn) then getterBody c.id c.plan args
    else if (StringFlags.builtin fn).isSome then StringFlags.FlagFlow.handler (scope c) fn self args
    else missing

theorem handles (c) : Flow.OrdinaryAccess.Dispatches machine (getter c) (read c) := by
  intro fn self args h out t
  rw [Flow.Linear.runs_iff]
  dsimp only [getter,read,effect]
  by_cases held : localVar h reader = some (.object fn)
  · rw [ite_eq_left held,ite_eq_left held,body_effect]
    cases c.plan <;> cases args <;> rfl
  rw [ite_eq_right held,ite_eq_right held]
  cases (StringFlags.builtin fn).isSome with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl,← Flow.Linear.runs_iff]
    exact StringFlags.FlagFlow.handles (scope c) fn self args

theorem getting {self fn out} (plan : c.plan = .once e s)
    (found : localVar h reader = some (.object fn))
    (ran : Runs machine (getter c fn self []) h out t) (ok : (out,t) ≠ unsupported h) :
    ∃ v, Mutated c.id h e t ∧ localVar t captured = some v ∧ out = .normal v := by
  obtain ⟨v,w,change,read,done⟩ := observed plan found
    (Option.some.inj ((handles c fn self []).mp ran)) ok
  cases done
  exact ⟨v,change,read,rfl⟩

end JsProof.Test262.RegExpZero.ZeroFlow

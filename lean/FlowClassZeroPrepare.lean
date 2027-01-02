import FlowClassZeroBody

/-! Set exec on the newly allocated literal before initializing the closed-over pending cell. -/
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
open RegExpArray.ArrayFlow (create create_effect)
open RegExpProtocol.ProtocolFlow (observe observe_iff inspected)

def install (c : Context) : Code Unit :=
  (assign c.id execKey (.object c.fn)).bind fun _ =>
    match c.plan with
    | .direct => .done ()
    | .once _ item => save pending (text item)

theorem install_effect (c h) : effect (install c) h = (prepare c h).map receipt := by
  rw [install,sequence,assign_effect,prepare]
  cases RegExpMatchReject.put h c.id execKey (.object c.fn) with
  | none => rfl
  | some u =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,receipt]
    cases c.plan <;> rfl

theorem ready : prepare c h = some t ↔ Prepared c h t := by
  refine ⟨prepared,?_⟩
  rintro ⟨u,seen,last⟩
  rw [prepare,assigned.mpr seen]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  cases b : c.plan with
  | direct => rw [b] at last;cases last;rfl
  | once => rw [b] at last;cases last.1;rfl

theorem prepared_iff : Runs machine (install c) h () t ↔ Prepared c h t :=
  (Flow.Linear.Commands.exact_run (install_effect ..)).trans ready

end JsProof.Test262.RegExpZero.ZeroFlow

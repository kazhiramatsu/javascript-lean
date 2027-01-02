import FlowClassZeroRun

/-! Recover the exact final heap in both directions, including for a handled conversion error. -/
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

theorem ran_iff : Trace p t ↔ run p = some t := by
  rw [trace_iff]
  constructor
  · rintro ⟨c,h,u,out,made,built,seen,ran,tested⟩
    rw [run,made]
    dsimp only
    rw [ready.mpr built,Option.bind_eq_bind,Option.bind_some,ite_eq_left (resolves.mpr seen),
      Objects.RegExpMatches.run_iff.mpr ran]
    exact inspected tested
  intro ok
  generalize eq : start p = site
  obtain ⟨c,h⟩ := site
  rw [run,eq] at ok
  obtain ⟨u,built,rest⟩ := Assign.bind_some_iff.mp ok
  by_cases found : RegExpMatch.resolve u (path c) = true
  · rw [ite_eq_left found] at rest
    obtain ⟨out,called,done⟩ := Assign.bind_some_iff.mp rest
    exact ⟨c,h,u,out,rfl,ready.mp built,resolves.mp found,
      Objects.RegExpMatches.run_iff.mp called,RegExpProtocol.observed done⟩
  rw [ite_eq_right found] at rest
  cases rest

def Complete (p : Program) := ∃ t, Trace p t

theorem checked_iff : Complete p ↔ check p = true := by
  rw [check]
  constructor
  · rintro ⟨w,ran⟩
    rw [ran_iff.mp ran]; rfl
  cases hit : run p with
  | none => intro no;cases no
  | some t => exact fun _ => ⟨t,ran_iff.mpr hit⟩

end JsProof.Test262.RegExpZero.ZeroFlow

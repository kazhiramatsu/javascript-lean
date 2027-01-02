import FlowClassRegExpBorrowCatch

/-! The receiver is retained across setup, invocation and catch. A
    rejected call passes its exact heap to the native error allocation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpBorrow.BorrowFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch machine expectTrue Confirms)
open Values (Datum Text)
open StringScripts (World proto getter)
open StringScripts.StringFlow (Code V basic basic_effect object allocate fire fires)
open RegExpMatch.AccessFlow (path path_effect resolves assign assign_effect assigned)
open RegExpCursor (Method)

def program (p : Program) : Code Unit :=
  (bindMethod p.method p.subject).bind fun v =>
    (attempt v p.text p.method).bind fun _ => observe p.expected

def Trace (p : Program) (u : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) initial)
    (Flow.VM.start (.done ()) u)

theorem trace_iff {p u} :
    Trace p u ↔ ∃ v h t, Bound p.method p.subject v h ∧ Rejected p.method h v p.text t ∧
      Caught t p.expected u ∧ p.expected = true := by
  rw [Trace,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨v,h,first,rest⟩
    obtain ⟨_,t,invoke,done⟩ := Runs.bind_iff.mp rest
    exact ⟨v,h,t,bind_iff.mp first,attempt_iff.mp invoke,observe_iff.mp done⟩
  rintro ⟨v,h,t,bound,raised,done⟩
  exact ⟨v,h,bind_iff.mpr bound,.bind (attempt_iff.mpr raised) (observe_iff.mpr done)⟩

def Complete (p : Program) := ∃ u, Trace p u

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨u,ran⟩
    obtain ⟨v,h,t,yes⟩ := trace_iff.mp ran
    exact ⟨v,h,t,u,yes⟩
  rintro ⟨v,h,t,u,yes⟩
  exact ⟨u,trace_iff.mpr ⟨v,h,t,yes⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpBorrow.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpBorrow.BorrowFlow

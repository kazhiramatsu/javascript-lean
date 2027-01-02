import FlowClassStringCastStep

/-! Concatenate two statement lists through the full counter and method state.
    The script includes at least one replacement dispatch. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCast.CastFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V OutcomeCode fire fires)
open StringCallback.CallFlow (observeResult observe_iff observes_iff)
open Values (Text)
variable {x y : Frame} {out : StringCallback.Trace}

def Trace (x : Frame) (xs : Program) (t : Frame) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile statement xs) x)
    (Flow.VM.start (.done ()) t)

theorem trace_iff {p} : Trace x p y ↔ Runs p x y := by
  rw [Trace,Flow.VM.execution_iff]
  induction p generalizing x with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq;exact .done,fun r => by cases r;rfl⟩
  | cons a rest ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,first,last⟩
      exact .next (step_iff.mp first) (ih.mp last)
    intro ok
    cases ok with
    | next first last => exact ⟨_,step_iff.mpr first,ih.mpr last⟩

theorem exact_iff {p} : Trace x p y ↔ run p x = some y := by
  rw [trace_iff]
  refine ⟨?_,runs⟩
  intro steps
  induction steps with
  | done => rfl
  | next first _ ih =>
    rw [run,exact_step.mpr first]
    exact ih

theorem append {p q} : Trace x (p ++ q) y ↔ ∃ t, Trace x p t ∧ Trace t q y :=
  Flow.Series.trace_append

def Complete (p : Program) := p.any invokedCall = true ∧ ∃ t, Trace {} p t

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨active,t,ran⟩ => ⟨StringReplace.listed _,active,t,trace_iff.mp ran⟩,
    fun ⟨_,active,t,ran⟩ => ⟨active,t,trace_iff.mpr ran⟩⟩

theorem check_iff {p} : Complete p ↔ check p = true := by
  refine ⟨?_,fun ok => complete_iff.mpr (verified ok)⟩
  rintro ⟨active,t,hit⟩
  rw [check,active,exact_iff.mp hit]
  rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringCast.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringCast.CastFlow

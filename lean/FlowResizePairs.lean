import FlowLinearObservations
import FlowResizeFillCast

/-! Keep both constructor loops in source order. Each inner callback
reports whether the Number/BigInt content types matched. Mismatched
pairs still execute their classification code. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizePairs
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Species (big)
open TypedArrayFamily (Visits visits_iff)
open Flow.Linear (Code machine)
open Flow.Linear.Observations (Collected)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e d : Element} {derived : Bool} {kinds : List Element}
open IteratorResizeCallback (shape)
open ResizeFill (branch branch_iff)
variable {act : Element → Element → Code Unit Bool} {goal : Element → Element → Prop}

def classify (e : Element) (derived : Bool) := branch (shape e derived)

def Classified (e : Element) :=
  ∀ derived, Trace (classify e derived) () (big e) ()

theorem classified_iff :
    Classified e ↔ ∀ derived, TypedRABFill.bigBranch e derived = some (big e) :=
  forall_congr' fun _ => branch_iff

def pair (derived : Bool) (d e : Element) (body : Code Unit Unit) : Code Unit Bool :=
  (classify d derived).bind fun target =>
  (classify e derived).bind fun source =>
    if target = source then body.bind fun _ => .done true else .done false

theorem matched {body : Code Unit Unit} (target : Classified d) (source : Classified e)
    (normal : big d = big e → Runs machine body () () ()) :
    Runs machine (pair derived d e body) () (decide (big d = big e)) () := by
  refine Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp (target derived),?_⟩
  refine Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp (source derived),?_⟩
  by_cases same : big d = big e
  · rw [ite_eq_left same,decide_eq_true same]
    exact Runs.bind_iff.mpr ⟨_,_,normal same,.done⟩
  · rw [ite_eq_right same,decide_eq_false same]
    exact .done

def Matrix (act : Element → Element → Code Unit Bool) (kinds : List Element) :=
  Collected (fun d => Flow.Events.compile (act d) kinds)
    (fun d => kinds.map (fun e => decide (big d = big e))) kinds

theorem matrix_iff :
    Matrix act kinds ↔ ∀ d ∈ kinds, ∀ e ∈ kinds,
      Runs machine (act d e) () (decide (big d = big e)) () := by
  rw [Matrix,Flow.Linear.Observations.all]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro _
  exact Flow.VM.execution_iff.symm.trans Flow.Linear.Observations.all

def Table (act : Element → Element → Code Unit Bool)
    (obligations : Element → Element → Prop) (kinds : List Element) :=
  Matrix act kinds ∧ Visits (fun d => Visits (obligations d) kinds) kinds

theorem table_iff {trials : Element → Element → Prop}
    (equivalent : ∀ d e, trials d e ↔ goal d e)
    (exec : ∀ d e, trials d e → Runs machine (act d e) () (decide (big d = big e)) ()) :
    Table act trials kinds ↔ Visits (fun d => Visits (goal d) kinds) kinds := by
  rw [Table,matrix_iff,visits_iff,visits_iff]
  constructor
  · intro all d md
    exact visits_iff.mpr fun e me => (equivalent d e).mp (visits_iff.mp (all.2 d md) e me)
  · intro all
    have h := fun d (md : d ∈ kinds) e (me : e ∈ kinds) =>
      (equivalent d e).mpr (visits_iff.mp (all d md) e me)
    exact ⟨fun d md e me => exec d e (h d md e me),fun d md => visits_iff.mpr (h d md)⟩

end JsProof.Test262.ResizePairs

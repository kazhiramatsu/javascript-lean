import FlowDataViewEvents
import Test262TypedArrayFamily

/-!
Constructor callbacks use fresh local stores. Record the argument of
every completed callback in order. Duplicate entries trigger separate
calls. This principle also applies to the outer factory loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayVisits
open Flow.Linear Objects.TypedArrays TypedArrayFamily
open DataViewFlow (Trace)
variable {A B : Type} {xs ys zs : List A} {f : A → Code Unit Unit}
  {cb : Element → Code Unit Unit} {kinds log : List Element} {fs : List Factory}


def record (f : A → Code Unit Unit) (x : A) : Code Unit A :=
  (f x).bind fun _ => .done x

def visit (f : A → Code Unit Unit) := Flow.Events.compile (record f)

theorem record_iff {x y : A} :
    Flow.Runs machine (record f x) () y () ↔ x = y ∧ Trace (f x) () () () := by
  rw [record,Flow.Runs.bind_iff,Trace,Flow.VM.execution_iff]
  constructor
  · rintro ⟨⟨⟩,⟨⟩,done,last⟩
    cases last
    exact ⟨rfl,done⟩
  · rintro ⟨rfl,done⟩
    exact ⟨(),(),done,.done⟩

theorem visit_iff :
    Trace (visit f xs) () zs () ↔ zs = xs ∧ ∀ x ∈ xs, Trace (f x) () () () := by
  rw [Trace,Flow.VM.execution_iff,visit]
  induction xs generalizing zs with
  | nil =>
    constructor
    · intro r; cases r; exact ⟨rfl,fun _ h => nomatch h⟩
    · rintro ⟨rfl,_⟩; exact .done
  | cons x xs ih =>
    rw [Flow.Events.cons]
    constructor
    · rintro ⟨e,⟨⟩,rest,head,tail,rfl⟩
      obtain ⟨rfl,one⟩ := record_iff.mp head
      obtain ⟨rfl,others⟩ := ih.mp tail
      refine ⟨rfl,?_⟩
      intro y mem
      cases mem with
      | head => exact one
      | tail _ m => exact others _ m
    · rintro ⟨rfl,all⟩
      exact ⟨x,(),xs,record_iff.mpr ⟨rfl,all _ (.head _)⟩,
        ih.mpr ⟨rfl,fun y m => all y (.tail _ m)⟩,rfl⟩

theorem split :
    Trace (visit f (xs ++ ys)) () zs () ↔
      ∃ left right, Trace (visit f xs) () left () ∧ Trace (visit f ys) () right () ∧
        zs = left ++ right := by
  rw [Trace,visit,Flow.Events.trace_append]
  exact ⟨fun ⟨l,⟨⟩,r,a,b,c⟩ => ⟨l,r,a,b,c⟩,fun ⟨l,r,a,b,c⟩ => ⟨l,(),r,a,b,c⟩⟩

theorem visits {success : Element → Prop}
    (step : ∀ kind, Trace (cb kind) () () () ↔ success kind) :
    Trace (visit cb kinds) () log () ↔ log = kinds ∧ Visits success kinds := by
  rw [visit_iff,visits_iff]
  exact and_congr_right fun _ => forall_congr' fun kind => forall_congr' fun _ => step kind

end JsProof.Test262.TypedArrayVisits

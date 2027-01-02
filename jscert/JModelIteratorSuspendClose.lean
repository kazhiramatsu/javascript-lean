import JModelIteratorDispose
import ObjectIteratorControlLaws

/-!
A return after a yield closes the inner record first and passes its completion, including a pending exception, to the outer close. Neither close can erase the effects of the other.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorSuspend
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist)
open Iteration.Helper (Machine Cell Memory Segment Phase Request phase Yielded finish finishClose)
open IteratorReturn (close close_eq)
variable {S : Type} {ops : Hooks (Cell S)} {h u : Memory S}
  {inner : Option Record} {outer : ObjectId} {q : Request} {m : Machine S}

def pair (ops : Hooks (Cell S)) (outer : ObjectId) :
    Option Record → Code (Memory S) (Objects.Completion Unit)
  | none => close ops outer (.normal ())
  | some r => (close ops r.iterator (.normal ())).bind fun pending => close ops outer pending

theorem pair_eq (ops : Hooks (Cell S)) (outer : ObjectId) (inner : Option Record) (h : Memory S) :
    effect (pair ops outer inner) h = Iteration.Helper.closePair ops h outer inner := by
  cases inner with
  | none => exact close_eq _ _ _ _
  | some r =>
    rw [pair,sequence,close_eq,Iteration.Helper.closePair]
    apply continue_eq
    rintro ⟨pending,t⟩
    exact close_eq _ _ _ _

theorem pair_iff {result : Objects.Completion Unit} :
    Ends (pair ops outer inner) h result u ↔
      Iteration.Helper.PairClosed ops h outer inner (result,u) := by
  rw [relation,Flow.Linear.runs_iff,pair_eq,Iteration.Helper.pair_iff]

theorem nested_iff {r : Record} {result : Objects.Completion Unit} :
    Ends (pair ops outer (some r)) h result u ↔
      ∃ pending t, Ends (close ops r.iterator (.normal ())) h pending t ∧
        Ends (close ops outer pending) t result u := by
  rw [pair,AsyncMachine.bind]

theorem error_priority {r : Record} {e : Objects.Value}
    (first : Ends (close ops r.iterator (.normal ())) h (.throwValue e) u)
    {reply : IteratorReturn.Returned} {t : Memory S}
    (second : Ends (IteratorReturn.invoke ops outer) u reply t) :
    Ends (pair ops outer (some r)) h (.throwValue e) t :=
  nested_iff.mpr ⟨_,_,first,IteratorReturn.pending second e⟩

end JsProof.JSCert.Registered.IteratorSuspend

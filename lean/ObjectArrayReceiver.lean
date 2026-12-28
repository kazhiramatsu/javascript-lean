import ObjectArrayCallbackPosition
import ObjectDelete

/-!
The callback's last argument is the original receiver, even if an
intermediate property used to obtain the receiver has been deleted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayCallback
open Values

variable {S : Type} {r : Request} {h t : Heap S} {i j : ObjectId} {a : Ops S}
  {out : Trail S} {e : Event} {fn : Invocation} {k : Key}

def LastArgument (fn : Invocation) (i : ObjectId) : Prop :=
  ∃ xs, fn.args = xs ++ [.object i]

theorem original_receiver (obj : r.receiver = .object i) (exec : Executes a h r out)
    (entry : e ∈ out.events) (called : e.call = some fn) : LastArgument fn i := by
  cases exec with
  | typeError | thrown => cases entry
  | ready prep visits =>
    obtain ⟨_,s,_,step,_,_,ran,rfl⟩ := visits.locate entry
    obtain ⟨x,_,_,_,plan,_⟩ := actual_invocation ran called
    rw [Loop.callFor,(prepared_object obj prep).1] at plan
    split at plan
    · cases acc : s.accumulator with
      | none => rw [acc] at plan; cases plan
      | some v =>
        rw [acc] at plan
        cases plan
        exact ⟨[v,x,indexValue step.event.index],rfl⟩
    · cases plan
      exact ⟨[x,indexValue step.event.index],rfl⟩

theorem after_delete (obj : r.receiver = .object i) (exec : Executes a h r out)
    (entry : e ∈ out.events) (called : e.call = some fn)
    {before : Heap S} (del : Deletion.Removed before j k (.normal true,t)) (ne : i ≠ j) :
    LastArgument fn i ∧ t.node i = before.node i ∧ ∃ z, t.node j = some z ∧ z.own k = none := by
  obtain ⟨_,_,_,next,missing,_⟩ := del.gone
  exact ⟨original_receiver obj exec entry called,(del.frame ne).1,_,next,missing⟩

end JsProof.Objects.ArrayCallback

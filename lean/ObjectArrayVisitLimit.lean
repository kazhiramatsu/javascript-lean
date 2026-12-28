import ObjectArrayCallbackTrace

/-!
Once the receiver length has been converted, even an effectful
species constructor, a rewritten prototype or a later callback
cannot extend the observable index range.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayCallback
open Values

variable {S : Type} {ops : Ops S} {q : Loop S} {r : Request}
  {h t u v : Heap S} {i len : Nat} {size : Value} {n : ArraySearch.Offset}
  {tr : Trail S} {e : Event}

theorem ready_length (ok : ready ops r i len h = some (.normal q,t)) :
    q.receiver = i ∧ q.length = len := by
  rw [ready] at ok
  split at ok
  · cases maker : r.method.allocation len with
    | none => rw [maker] at ok;cases ok;exact ⟨rfl,rfl⟩
    | some count =>
      rw [maker] at ok
      obtain ⟨⟨status,_⟩,_,last⟩ := Assign.map_some ok
      cases status with
      | normal => cases last; exact ⟨rfl,rfl⟩
      | _ => cases last
  · cases ok

theorem Executes.after_conversion
    (exec : Executes ops h r tr)
    (boxed : ArraySearch.toObject ops.base h r.receiver = some (.normal i,t))
    (found : ops.base.get t i Assign.lengthKey = some (.normal size,u))
    (converted : ops.base.convert u size = some (.normal n,v))
    (seen : e ∈ tr.events) : e.index < ArraySearch.toLength n := by
  cases exec with
  | typeError | thrown => cases seen
  | ready prep visits =>
    rw [captured boxed found converted] at prep
    rw [← (ready_length prep).2]
    obtain ⟨_,_,_,_,_,inside,tick,rfl⟩ := visits.locate seen
    rw [tick_index tick]
    exact ArraySearch.Window.within inside

theorem Executes.after_numeric_length
    (exec : Executes ops h r tr)
    (boxed : ArraySearch.toObject ops.base h r.receiver = some (.normal i,t))
    (found : ops.base.get t i Assign.lengthKey = some (.normal (indexValue len),u))
    (converted : ops.base.convert u (indexValue len) =
      some (.normal (ArraySearch.truncate (.ofNat len)),v))
    (safe : len ≤ ArraySearch.limit) (seen : e ∈ tr.events) : e.index < len := by
  have small := exec.after_conversion boxed found converted seen
  rwa [ArraySearch.length_nat safe] at small

end JsProof.Objects.ArrayCallback

import ObjectDefineProperties

/-! A successful descriptor read with an immediately failing hook
cannot have invoked it. Any implementations of the call hooks therefore
give the very same successful result. IsCallable is held fixed. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Properties.NoCall
variable {S : Type}

def fail : Calls S := fun _ _ _ h => (.typeError,h)
def silent (a : Heap S → ObjectId → Bool) : Hooks S := ⟨fail,a⟩

variable {h t : Heap S} {test : Heap S → ObjectId → Bool}

theorem transfer_read (call : Calls S)
    (ok : readDescriptor fail h self desc = (.normal v,t)) :
    readDescriptor call h self desc = (.normal v,t) := by
  cases desc with
  | none => exact ok
  | some d =>
    cases d with
    | data => exact ok
    | accessor method =>
      cases method with
      | none => exact ok
      | some => cases ok

theorem transfer_get (call : Calls S)
    (ok : get fail h i k self fuel = some (.normal v,t)) :
    Get call h i k self fuel (.normal v,t) := by
  obtain ⟨_,seen,read⟩ := get_iff.mpr ok
  exact ⟨_,seen,read_iff.mpr (transfer_read call (read_iff.mp read))⟩

theorem transfer_fetch (call : Calls S)
    (ok : fetch (silent test) i n h d f = some (.normal x,t)) :
    fetch ⟨call,test⟩ i n h d f = some (.normal x,t) := by
  unfold fetch at *
  cases found : search h i f.key n with
  | none => rw [found] at ok;cases ok
  | some hit =>
    rw [found] at ok
    cases hit with
    | none => exact ok
    | some site =>
      obtain ⟨owner,desc⟩ := site
      cases desc with
      | data => exact ok
      | accessor k =>
        cases k with
        | none => exact ok
        | some => cases ok

theorem transfer_convert (call : Calls S)
    (ok : convert (silent test) i n h d fs = some (.normal x,t)) :
    convert ⟨call,test⟩ i n h d fs = some (.normal x,t) := by
  induction fs generalizing h d with
  | nil => exact ok
  | cons f fs ih =>
    rw [convert] at ok ⊢
    cases found : fetch (silent test) i n h d f with
    | none => rw [found] at ok;cases ok
    | some out =>
      obtain ⟨c,u⟩ := out
      rw [found] at ok
      cases c with
      | normal =>
        rw [transfer_fetch call found]
        exact ih ok
      | _ => cases ok

theorem transfer_descriptor (call : Calls S) {v : Value}
    (ok : toDescriptor (silent test) h n v = some (.normal x,t)) :
    toDescriptor ⟨call,test⟩ h n v = some (.normal x,t) := by
  cases v with
  | object => exact transfer_convert call ok
  | _ => cases ok

end JsProof.Objects.Properties.NoCall

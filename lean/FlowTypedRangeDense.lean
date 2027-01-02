import ObjectArrayDenseFill
import FlowLinearStore

/-! Script-side creation of a dense ordinary array. This loop stores
a value at each initially empty index in order. Its soundness proof
is independent of the number of elements. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.DenseFill
open Objects (Object ObjectId)
open Objects.Arrays (resize writeElement length_bound)
open Objects.Arrays.DenseFill (state empty Prefix)
open Objects.Assign (indexKey)
open Linear (Code store store_then store_trace)
variable {p : Option ObjectId} {v : Objects.Value} {n k : Nat} {s t : Object}

def accept (out : Bool × Object) : Code Object Unit :=
  if out.1 then .write out.2 (.done ()) else .blocked "ordinary Array write rejected"

def grow (n : Nat) : Code Object Unit := .read fun o => accept (resize o 0 n)

def assign (n : Nat) (v : Objects.Value) : Nat → Code Object Unit
  | 0 => grow n
  | k+1 => (assign n v k).bind fun _ => .read fun o => accept (writeElement o n true (indexKey k) v)

def Built (p : Option ObjectId) (n : Nat) (v : Objects.Value) (k : Nat) :=
  VM.Trace Linear.expansion (VM.start (assign n v k) (empty p))
    (VM.start (.done ()) (state p n v k))

theorem assigned (bound : n ≤ Objects.Arrays.maxLength) (within : k ≤ n) : Built p n v k := by
  rw [Built,store_trace]
  induction k with
  | zero =>
    rw [assign,grow,Linear.store_read,Objects.Arrays.DenseFill.resized p n v]
    rfl
  | succ k ih =>
    rw [assign,store_then,ih (Nat.le_trans (Nat.le_succ _) within)]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [Linear.store_read,Objects.Arrays.DenseFill.each p v bound within]
    rfl

theorem prefix_iff (within : k ≤ n) : (Built p n v k ∧ n ≤ Objects.Arrays.maxLength) ↔
    Prefix p n v k := by
  constructor
  · intro ok; exact Objects.Arrays.DenseFill.built ok.2 within
  · intro ok
    have bound := length_bound ok.size
    exact ⟨assigned bound within,bound⟩

end JsProof.Flow.DenseFill

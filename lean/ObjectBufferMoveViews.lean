import ObjectBufferMove
import ObjectTypedArrayElement

/-!
Each Uint8Array uses its actual fixed or length-tracking geometry. Dense writes
are checked against the byte encoder and store relation in both agent byte orders.
The old view becomes out of bounds even when the destination has the same size.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Buffers.Move
open JsProof.Values DataViews
open TypedArrays (Witness View)

def arrayView (id n : Nat) (limit : Option Nat) : View :=
  ⟨.uint8,id,0,if limit.isSome then none else some n⟩

def live (id n : Nat) (limit : Option Nat) : Witness :=
  ⟨id+1,arrayView id n limit,.live n⟩

theorem live_length (id n : Nat) (limit : Option Nat) :
    (live id n limit).length = some n := by
  have fit : (arrayView id n limit).Fits n := by
    cases limit with
    | none =>
      apply (TypedArrays.fixed_iff (count := n) rfl).mpr
      change 0 + n * 1 ≤ n
      rw [Nat.mul_one,Nat.zero_add]; exact Nat.le_refl _
    | some m =>
      apply (TypedArrays.tracking_iff rfl).mpr
      exact Nat.zero_le _
  rw [live,TypedArrays.live_length fit]
  cases limit
  · rfl
  · change some ((n-0)/1) = some n
    rw [Nat.sub_zero,Nat.div_one]

theorem gone (id n : Nat) (limit : Option Nat) :
    let w : Witness := ⟨id+1,arrayView id n limit,.detached⟩
    w.outOfBounds = true ∧ w.length = none ∧ w.byteLength = 0 ∧ w.byteOffset = 0 :=
  ⟨rfl,TypedArrays.out_of_bounds rfl⟩

def lane (id i : Nat) (le : Bool) : Span := ⟨id,i,1,le⟩

theorem lane_read (id i : Nat) (le : Bool) (h : Bytes) :
    (lane id i le).read h = (h id i).toNat := by
  cases le <;> simp [Span.read,lane,pack]

def write (id i v : Nat) (h : Bytes) : Option Bytes :=
  match Format.uint8.encode (sizeValue v) with
  | some (word,false) => some ((lane id i true).write word h)
  | _ => none

theorem write_stores {id i v h t} (done : write id i v h = some t) (le : Bool) :
    ∃ word, Format.uint8.encode (sizeValue v) = some (word,false) ∧
      Stores (lane id i le) word h t := by
  unfold write at done
  cases enc : Format.uint8.encode (sizeValue v) with
  | none => rw [enc] at done; cases done
  | some pair =>
    obtain ⟨word,flag⟩ := pair
    rw [enc] at done
    cases flag
    · cases done
      refine ⟨word,rfl,?_⟩
      have s := (lane id i true).stores word h
      refine ⟨?_,s.outside⟩
      intro j small
      have eq := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show j < 1 from small))
      cases eq
      cases le <;> exact s.inside 0 (Nat.zero_lt_one)
    · cases done

def paint (id : Nat) : Nat → List Nat → Bytes → Option Bytes
  | _, [], h => some h
  | i, x::xs, h => (write id i x h).bind (paint id (i+1) xs)

inductive Painted (id : Nat) (le : Bool) : Nat → List Nat → Bytes → Bytes → Prop
  | nil : Painted id le i [] h h
  | cons : Format.uint8.encode (sizeValue v) = some (word,false) →
      Stores (lane id i le) word h k → Painted id le (i+1) vs k t →
      Painted id le i (v::vs) h t

theorem paint_sound {id i vs h t} (done : paint id i vs h = some t) (le : Bool) :
    Painted id le i vs h t := by
  induction vs generalizing i h with
  | nil => cases done; exact .nil
  | cons v vs ih =>
    rw [paint] at done
    cases step : write id i v h with
    | none => rw [step] at done; cases done
    | some k =>
      rw [step] at done
      obtain ⟨word,enc,store⟩ := write_stores step le
      exact .cons enc store (ih done)

theorem Painted.earlier {id le i vs h t} (done : Painted id le i vs h t) {j : Nat}
    (old : j < i) : t id j = h id j := by
  induction done with
  | nil => rfl
  | cons _ store _ ih =>
    exact (ih (Nat.lt_succ_of_lt old)).trans (store.outside _ _ (.inr (.inl old)))

theorem Painted.head {id le i v vs h t} (done : Painted id le i (v::vs) h t) :
    ∃ word, Format.uint8.encode (sizeValue v) = some (word,false) ∧
      (lane id i le).read t = word := by
  cases done with
  | cons enc store tail =>
    have bound := (Format.encoded enc).1
    refine ⟨_,enc,?_⟩
    rw [lane_read,tail.earlier (Nat.lt_succ_self _),← lane_read id i le]
    exact store.recovered.trans (Nat.mod_eq_of_lt bound)

def entry {α : Type} : List α → Nat → Option α
  | [],_ => none
  | h::_,0 => some h
  | _::t,n+1 => entry t n

theorem entry_bound {α : Type} {xs : List α} {i} :
    (∃ v, entry xs i = some v) ↔ i < xs.length := by
  induction xs generalizing i with
  | nil =>
    constructor
    · rintro ⟨v,h⟩; cases h
    · intro h; exact False.elim (Nat.not_lt_zero _ h)
  | cons x xs ih =>
    cases i
    · exact ⟨fun _ => Nat.zero_lt_succ _,fun _ => ⟨x,rfl⟩⟩
    · rw [List.length_cons,Nat.succ_lt_succ_iff]
      exact ih

theorem Painted.at_offset {id le i vs h t} (done : Painted id le i vs h t)
    {offset v} (item : entry vs offset = some v) :
    ∃ word, Format.uint8.encode (sizeValue v) = some (word,false) ∧
      (lane id (i+offset) le).read t = word := by
  induction done generalizing offset with
  | nil => change none = some v at item; cases item
  | cons enc store rest ih =>
    cases offset with
    | zero =>
      have eq := Option.some.inj item
      rw [← eq]
      exact (Painted.cons enc store rest).head
    | succ j =>
      rw [Nat.add_succ,← Nat.succ_add]
      exact ih (offset := j) item

def peek (id : Nat) (h : Bytes) (le : Bool) (i : Nat) :=
  Format.uint8.decode ((lane id i le).read h)

theorem Copy.index {src dst old next h t} (ok : Copy src dst old next h t) {i}
    (inside : i < next) (le : Bool) :
    peek dst t le i = if i < old then peek src h le i else sizeValue 0 := by
  unfold peek
  rw [lane_read,lane_read,ok.determined inside]
  split <;> rfl

end JsProof.Objects.Buffers.Move

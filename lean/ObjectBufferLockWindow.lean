import ObjectBufferLockConversion
import ObjectBufferSlice

/-!
Immutable ArrayBuffers draft of 2026-11-13 §25.1.6.8. Remember the clamped final index separately from the nonnegative length. The source may become detached or shrink at either conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Buffers.Lock.Window
open JsProof.Values DataViews

structure Bounds where
  first : Nat
  last : Nat
  deriving DecidableEq, Repr

def Bounds.view (w : Bounds) : Slice.Window := ⟨w.first,w.last - w.first⟩

def bounds (n : Nat) (a z : Option Number) : Bounds :=
  let lo := ArrayEdit.relative n (ArraySearch.truncate (a.getD .nan))
  let hi := match z with
    | some v => ArrayEdit.relative n (ArraySearch.truncate v)
    | none => n
  ⟨lo,hi⟩

theorem agreed (n : Nat) (a z : Option Number) :
    (bounds n a z).view = Slice.interval n (a.getD .nan) z := by
  cases z <;> rfl

theorem defaults (n : Nat) : bounds n none none = ⟨0,n⟩ := by
  rw [bounds,show (Option.none.getD Number.nan) = .nan from rfl]
  have zero : ArrayEdit.relative n (ArraySearch.truncate .nan) = 0 :=
    Nat.min_eq_right (Nat.zero_le _)
  rw [zero]

theorem clamped (n : Nat) (a z : Option Number) :
    (bounds n a z).first ≤ n ∧ (bounds n a z).last ≤ n := by
  refine ⟨ArrayEdit.relative_le ..,?_⟩
  cases z
  · exact Nat.le_refl _
  · exact ArrayEdit.relative_le ..

abbrev Result := Except Fault Slice.Window

/-- API-level errors are explicit. A conversion replacing the receiver's
ordinary storage with a shared one lies outside this slice model. -/
def finish (b : Buffer) (w : Bounds) : Option Result :=
  match b.slots with
  | .shared .. => none
  | .detached _ => some (.error .detached)
  | .array n _ => some (if n < w.last then .error .range else .ok w.view)

inductive Finished (w : Bounds) : Buffer → Result → Prop where
  | detached : Finished w ⟨.detached cap,flag⟩ (.error .detached)
  | range : n < w.last → Finished w ⟨.array n cap,flag⟩ (.error .range)
  | ready : w.last ≤ n → Finished w ⟨.array n cap,flag⟩ (.ok w.view)

theorem finish_iff {b w out} : finish b w = some out ↔ Finished w b out := by
  constructor
  · intro hit
    obtain ⟨slots,flag⟩ := b
    cases slots with
    | shared => cases hit
    | detached => cases hit; exact .detached
    | array n cap =>
      by_cases lt : n < w.last
      · change some (if n < w.last then _ else _) = _ at hit
        rw [ite_eq_left lt] at hit
        cases hit
        exact .range lt
      · change some (if n < w.last then _ else _) = _ at hit
        rw [ite_eq_right lt] at hit
        cases hit
        exact .ready (Nat.le_of_not_lt lt)
  · intro stage
    cases stage with
    | detached => rfl
    | range lt => simp only [finish,ite_eq_left lt]
    | ready hi => simp only [finish,ite_eq_right (Nat.not_lt_of_ge hi)]

theorem still_outside (w : Bounds) (empty : w.last ≤ w.first) (short : n < w.last)
    (cap : Option Nat) (flag : Bool) :
    w.view.count = 0 ∧ finish ⟨.array n cap,flag⟩ w = some (.error .range) :=
  ⟨Nat.sub_eq_zero_of_le empty,finish_iff.mpr (.range short)⟩

theorem Finished.available {w b v} (done : Finished w b (.ok v))
    {i} (inside : i < v.count) : v.first+i < b.slots.size := by
  cases done with
  | ready hi =>
    change w.first+i < _
    change i < w.last - w.first at inside
    by_cases order : w.first ≤ w.last
    · have bound := Nat.add_lt_add_left inside w.first
      rw [Nat.add_sub_of_le order] at bound
      exact Nat.lt_of_lt_of_le bound hi
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge order)] at inside
      exact False.elim (Nat.not_lt_zero _ inside)

def target (v : Slice.Window) : Buffer := ⟨.array v.count none,true⟩

theorem created (v : Slice.Window) :
    enter .getter (some (target v)) = .observed true ∧
    inspect .resizable (some (target v).slots) = .normal (flagValue false) ∧
    inspect (.byteLength false) (some (target v).slots) = .normal (sizeValue v.count) :=
  ⟨rfl,rfl,rfl⟩

theorem Finished.copies {w b v src dst} (done : Finished w b (.ok v))
    (other : src ≠ dst) (h : Bytes) :
    Slice.Copied src dst v.first v.count h (Slice.copy src dst v.first v.count h) ∧
    ∀ i, i < v.count → v.first+i < b.slots.size :=
  ⟨Slice.copied other _ _ _,fun _ => done.available⟩

end JsProof.Objects.Buffers.Lock.Window

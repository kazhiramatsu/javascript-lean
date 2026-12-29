import ObjectDataViewRules

/-!
ECMA-262 (2025) §23.2.5.1.3. The caller has already allocated a
typed receiver after reading the prototype. Offset conversion precedes
alignment. Only an aligned offset allows an explicit length conversion.
Observe detachment and byte length after both conversions. Unlike the
DataView constructor there is no early buffer byte-length snapshot.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Region
open Values

open DataViews (Error Conversion)

structure Input (S : Type) where
  element : Element
  buffer : ObjectId
  fixed : Bool
  offset : Conversion S Nat
  count : Option (Conversion S Nat)
  observe : S → Capacity

inductive Fault where
  | offset (cause : Error)
  | misaligned
  | length (cause : Error)
  | detached
  | remainder
  | offsetRange
  | capacity
  deriving Repr, DecidableEq, Lean.ToExpr

def Fault.error : Fault → Error
  | .offset e | .length e => e
  | .detached => .typeError
  | _ => .rangeError

abbrev Size := Except Fault (Option Nat)
abbrev Output (S : Type) := Except Fault Witness × S

def extent (e : Element) (fixed : Bool) (start size : Nat) : Option Nat → Size
  | some n => if start+n*e.bytes ≤ size then .ok (some n) else .error .capacity
  | none =>
    if fixed = true ∧ size % e.bytes ≠ 0 then .error .remainder
    else if start ≤ size then .ok (if fixed then some ((size-start)/e.bytes) else none)
    else .error .offsetRange

inductive Extent (e : Element) (fixed : Bool) (start size : Nat) : Option Nat → Size → Prop where
  | explicit : start+n*e.bytes ≤ size → Extent e fixed start size (some n) (.ok (some n))
  | excessive : size < start+n*e.bytes → Extent e fixed start size (some n) (.error .capacity)
  | uneven : fixed = true → size % e.bytes ≠ 0 → Extent e fixed start size none (.error .remainder)
  | outside : (fixed = true → size % e.bytes = 0) → size < start →
      Extent e fixed start size none (.error .offsetRange)
  | implicit : fixed = true → size % e.bytes = 0 → start ≤ size →
      Extent e fixed start size none (.ok (some ((size-start)/e.bytes)))
  | auto : fixed = false → start ≤ size → Extent e fixed start size none (.ok none)

section
variable {e : Element} {fixed : Bool} {start size : Nat} {count : Option Nat}

theorem extent_iff {out : Size} :
    extent e fixed start size count = out ↔ Extent e fixed start size count out := by
  constructor
  · rintro rfl
    cases count with
    | some n =>
      rw [extent]
      by_cases fit : start+n*e.bytes ≤ size
      · rw [ite_eq_left fit]
        exact .explicit fit
      · rw [ite_eq_right fit]
        exact .excessive (Nat.lt_of_not_ge fit)
    | none =>
      rw [extent]
      cases fixed with
      | false =>
        change Extent _ false _ _ _ (if start ≤ size then .ok none else .error .offsetRange)
        by_cases fit : start ≤ size
        · rw [ite_eq_left fit]
          exact .auto rfl fit
        · rw [ite_eq_right fit]
          exact .outside (fun bad => by cases bad) (Nat.lt_of_not_ge fit)
      | true =>
        by_cases whole : size % e.bytes = 0
        · rw [ite_eq_right (fun neq => neq.2 whole)]
          by_cases fit : start ≤ size
          · rw [ite_eq_left fit]
            exact .implicit rfl whole fit
          · rw [ite_eq_right fit]
            exact .outside (fun _ => whole) (Nat.lt_of_not_ge fit)
        · rw [ite_eq_left ⟨rfl,whole⟩]
          exact .uneven rfl whole
  · intro deriv
    cases deriv with
    | explicit good => rw [extent,ite_eq_left good]
    | excessive bad => rw [extent,ite_eq_right (Nat.not_le_of_lt bad)]
    | uneven fix bad => rw [extent,ite_eq_left ⟨fix,bad⟩]
    | outside whole bad =>
      rw [extent,ite_eq_right _,ite_eq_right (Nat.not_le_of_lt bad)]
      exact fun h => h.2 (whole h.1)
    | implicit fix good fit =>
      rw [extent,fix,ite_eq_right (fun h => h.2 good),
        ite_eq_left fit];rfl
    | auto fix fit =>
      rw [extent,fix,ite_eq_right (fun bad => by cases bad.1),ite_eq_left fit]
      rfl

theorem Extent.safe {n : Option Nat} (ok : Extent e fixed start size count (.ok n))
    (buffer : ObjectId) : (View.mk e buffer start n).Fits size := by
  cases ok with
  | explicit good => exact (fixed_iff rfl).mpr good
  | implicit _ _ fit =>
    apply (fixed_iff rfl).mpr
    have le := Nat.div_mul_le_self (size-start) e.bytes
    exact Nat.le_trans (Nat.add_le_add_left le _) (Nat.le_of_eq (Nat.add_sub_of_le fit))
  | auto _ fit => exact (tracking_iff rfl).mpr fit

end

variable {S : Type}

def finish (p : Input S) (i : ObjectId) (start : Nat) (n : Option Nat) (h : S) : Output S :=
  match p.observe h with
  | .detached => (.error .detached,h)
  | .live bytes =>
    match extent p.element p.fixed start bytes n with
    | .error reason => (.error reason,h)
    | .ok length => (.ok ⟨i,⟨p.element,p.buffer,start,length⟩,.live bytes⟩,h)

def afterOffset (p : Input S) (i : ObjectId) (start : Nat) (h : S) : Output S :=
  if start % p.element.bytes ≠ 0 then (.error .misaligned,h)
  else match p.count with
  | none => finish p i start none h
  | some convert =>
    match convert h with
    | (.error e,t) => (.error (.length e),t)
    | (.ok n,t) => finish p i start (some n) t

def run (p : Input S) (i : ObjectId) (h : S) : Output S :=
  match p.offset h with
  | (.error e,t) => (.error (.offset e),t)
  | (.ok start,t) => afterOffset p i start t

inductive Checked (p : Input S) (i : ObjectId) (start : Nat) (n : Option Nat)
    (h : S) : Output S → Prop where
  | detached : p.observe h = .detached → Checked p i start n h (.error .detached,h)
  | failed : p.observe h = .live size →
      Extent p.element p.fixed start size n (.error reason) →
      Checked p i start n h (.error reason,h)
  | success : p.observe h = .live size →
      Extent p.element p.fixed start size n (.ok length) →
      Checked p i start n h (.ok ⟨i,⟨p.element,p.buffer,start,length⟩,.live size⟩,h)

inductive Counted (p : Input S) (i : ObjectId) (start : Nat) (h : S) : Output S → Prop where
  | omitted : p.count = none → Checked p i start none h out → Counted p i start h out
  | abrupt : p.count = some conv → conv h = (.error why,t) → Counted p i start h (.error (.length why),t)
  | supplied : p.count = some conv → conv h = (.ok n,t) →
      Checked p i start (some n) t out → Counted p i start h out

inductive Constructed (p : Input S) (i : ObjectId) (h : S) : Output S → Prop where
  | abrupt : p.offset h = (.error why,t) → Constructed p i h (.error (.offset why),t)
  | misaligned : p.offset h = (.ok start,t) → start % p.element.bytes ≠ 0 →
      Constructed p i h (.error .misaligned,t)
  | aligned : p.offset h = (.ok start,t) → start % p.element.bytes = 0 →
      Counted p i start t out → Constructed p i h out

end JsProof.Objects.TypedArrays.Region

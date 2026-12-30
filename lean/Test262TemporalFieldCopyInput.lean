import Test262TemporalFieldCopyBag

/-!
Select defined values in family-specific field lists. Unknown plural
or time fields do not participate in date conversion. A supplied month
and monthCode must agree before any clamping takes place.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldCopy
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Ready New)
open TemporalTypes (Part Clean)
open TemporalHelpers (Helper)
open Rounding (Civil)

/-- Restrict the supported inputs to primitives which are already exact
integers, valid ISO month codes or explicit undefined. -/
def decode (s : Text) : Option Nat :=
  (List.range' 1 12).find? fun m => decide (TemporalHelpers.monthCode m = s)

def admissible (xs : Bag) (k : Part) : Bool :=
  match read xs k with
  | .missing => true
  | .integer n =>
    decide (k ≠ .monthCode ∧ k ≠ .offset ∧ ((k = .day ∨ k = .month) → 0 < n))
  | .text s => decide (k = .monthCode) && (decode s).isSome
  | _ => false

def clean (f : Family) (xs : Bag) :=
  f == .duration || (!present xs .calendar && !present xs .timeZone)

/-- Constructible primitives, at least one relevant field and no
    branded or zone-bearing update records. -/
def allowed (f : Family) (xs : Bag) : Bool :=
  xs.all (fun pair => pair.2.safe) && clean f xs &&
    (keys f).any (present xs) && (keys f).all (admissible xs)

def pick (xs : Bag) (f : Family) (k : Part) (old : Int) : Int :=
  if k ∈ keys f then
    match read xs k with
    | .integer n => n
    | _ => old
  else old

def code (xs : Bag) (f : Family) : Option Nat :=
  if .monthCode ∈ keys f then
    match read xs .monthCode with
    | .text s => decode s
    | _ => none
  else none

def agrees (xs : Bag) (f : Family) : Bool :=
  match code xs f,read xs .month with
  | some m, .integer n => decide ((m : Int) = n)
  | _,_ => true

variable {S : Type} {r : Realm} {w t u v z : World S} {i j b : ObjectId}
  {xs : Bag} {k : Part} {f : Family} {x y : Payload} {strict : Bool}

theorem ignored (h : k ∉ keys f) (xs : Bag) (old : Int) : pick xs f k old = old := by
  rw [pick,ite_eq_right h]

theorem inherited (h : read xs k = .missing) (f : Family) (old : Int) : pick xs f k old = old := by
  rw [pick,h]
  split <;> rfl

theorem copied {n : Int} (h : read xs k = .integer n) (mem : k ∈ keys f) (old : Int) :
    pick xs f k old = n := by rw [pick,ite_eq_left mem,h]

theorem exactEntry {a : Literal} (h : xs.all (fun pair => pair.2.safe) = true)
    (m : (k,a) ∈ xs) : a.Exact := by
  induction xs with
  | nil => cases m
  | cons p xs ih =>
    have step := Bool.and_eq_true_iff.mp h
    cases m with
    | head => exact Literal.exact_value step.1
    | tail _ next => exact ih step.2 next

theorem member {ds : List Part} (h : ds.any (present xs) = true) :
    ∃ k ∈ ds, read xs k ≠ .missing := by
  induction ds with
  | nil => cases h
  | cons d ds ih =>
    cases e : present xs d with
    | true => exact ⟨d,.head _,of_decide_eq_true e⟩
    | false =>
      rw [List.any_cons,e] at h
      obtain ⟨k,mem,v⟩ := ih h
      exact ⟨k,.tail _ mem,v⟩

structure Allowed (f : Family) (xs : Bag) : Prop where
  exactNumber : ∀ k a, (k,a) ∈ xs → a.Exact
  ordinary : clean f xs = true
  nonempty : ∃ k ∈ keys f, read xs k ≠ .missing
  fields : (keys f).all (admissible xs) = true
  consistent : agrees xs f = true

theorem checked (h : (allowed f xs && agrees xs f) = true) : Allowed f xs := by
  simp only [allowed,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨safe,no⟩,someKey⟩,all⟩,matchCode⟩ := h
  exact ⟨fun _ _ m => exactEntry safe m,no,member someKey,all,matchCode⟩

end JsProof.Test262.TemporalFieldCopy

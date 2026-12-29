import Test262DateFields
import ObjectAssignPlan

/-!
Date.UTC supplies a missing year as undefined, day as one, and all
other absent fields as zero. An explicitly supplied undefined keeps
its place. All seven conversions precede the non-finite test.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateFields
open Objects.Dates
open Objects.Assign (bind_some_iff)

def zero : Term := .integer false 0
def defaults : List Term := [.undef,zero,.integer false 1,zero,zero,zero,zero]

def fill : List Term → List Term → List Term
  | [],_ => []
  | d::ds,[] => d :: fill ds []
  | _::ds,x::xs => x :: fill ds xs

theorem length_fill (ds xs : List Term) : (fill ds xs).length = ds.length := by
  induction ds generalizing xs with
  | nil => rfl
  | cons d ds ih => cases xs <;> rw [fill,List.length_cons,ih,List.length_cons]

def convert : List Term → Option (List Epoch)
  | [] => some []
  | x::xs => do return (← field x) :: (← convert xs)

inductive Converted : List Term → List Epoch → Prop where
  | done : Converted [] []
  | more : FieldOf a n → Converted xs ns → Converted (a::xs) (n::ns)

theorem converted {xs ns} (ok : convert xs = some ns) : Converted xs ns := by
  induction xs generalizing ns with
  | nil => cases ok; exact .done
  | cons a xs ih =>
    rw [convert] at ok
    obtain ⟨x,value,ok⟩ := bind_some_iff.mp ok
    obtain ⟨more,tail,ok⟩ := bind_some_iff.mp ok
    cases ok
    exact .more (projected value) (ih tail)

theorem Converted.length {xs ns} (trace : Converted xs ns) : ns.length = xs.length := by
  induction trace with
  | done => rfl
  | more _ _ ih => rw [List.length_cons,List.length_cons,ih]

theorem invalid {ns} (bad : integers ns = none) : Epoch.invalid ∈ ns := by
  induction ns with
  | nil => cases bad
  | cons x ns ih =>
    cases x with
    | invalid => exact .head _
    | finite n =>
      cases hit : integers ns with
      | none => exact .tail _ (ih hit)
      | some xs => rw [integers,hit] at bad; cases bad

def separate : List Int → Option Parts
  | [y,m,d,h,minute,s,ms] => some ⟨y,m,d,h,minute,s,ms⟩
  | _ => none

def calendar (ns : List Epoch) : Option Epoch :=
  match integers ns with
  | none => some .invalid
  | some xs => do
    let p ← separate xs
    (Input.fields p).eval

inductive Calendar : List Epoch → Epoch → Prop where
  | nonfinite : Epoch.invalid ∈ ns → Calendar ns .invalid
  | civil : integers ns = some xs → separate xs = some p →
      Construct (.fields p) e → Calendar ns e

theorem computed {ns e} (hit : calendar ns = some e) : Calendar ns e ∧ e.Valid := by
  cases seen : integers ns with
  | none =>
    rw [calendar,seen] at hit
    cases hit
    exact ⟨.nonfinite (invalid seen),trivial⟩
  | some xs =>
    rw [calendar,seen] at hit
    obtain ⟨p,parts,made⟩ := bind_some_iff.mp hit
    obtain ⟨done,valid⟩ := construct made
    exact ⟨.civil seen parts done,valid⟩

def evaluate (xs : List Term) : Option Epoch := convert (fill defaults xs) >>= calendar

structure Evaluated (xs : List Term) (e : Epoch) : Prop where
  trace : ∃ ns, Converted (fill defaults xs) ns ∧ ns.length = 7 ∧ Calendar ns e
  valid : e.Valid

theorem evaluated {xs e} (hit : evaluate xs = some e) : Evaluated xs e := by
  obtain ⟨ns,run,made⟩ := bind_some_iff.mp hit
  obtain ⟨done,valid⟩ := computed made
  have cv := converted run
  exact ⟨⟨ns,cv,cv.length.trans (length_fill defaults xs),done⟩,valid⟩

def result : Epoch → Values.Number
  | .invalid => .nan
  | .finite n => .ofInt n

theorem missing_year : Evaluated [] .invalid := evaluated rfl
theorem explicit_month : Evaluated [.integer false 1970,.undef] .invalid := evaluated rfl
theorem default_month : Evaluated [.integer false 1970] (.finite 0) := evaluated (by rfl)

end JsProof.Test262.DateFields

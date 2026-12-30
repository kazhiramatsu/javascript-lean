import Test262IntlDateEdgeRead
import Test262DateStaticsRealm
import ObjectDateCallNow
import Test262Reflexivity

/-!
Tie every millisecond to the evaluated dateConstants.js environment, including arithmetic just outside each TimeClip bound. The one current-time reading remains symbolic throughout the proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateEdge
open Values Objects


set_option exponentiation.threshold 4096
open Dates (Epoch limit)
open Values (Number)
abbrev Clock := Dates.CallNow.Reading

def literal (last : Bool) (shift : Option Bool) : DateExpr.Expr :=
  ⟨.localVar (if last then "end_of_time" else "start_of_time"),
    match shift with
    | none => []
    | some add => [(if add then DateExpr.Op.add else .sub,.literal 1)]⟩

def endpoint (last : Bool) (shift : Option Bool) : Int :=
  let t := if last then limit else -limit
  match shift with
  | none => t
  | some true => t + 1
  | some false => t - 1

def Point.instant (now : Clock) : Point → Int
  | .clock => now.milliseconds
  | .edge last shift => endpoint last shift

def Point.invalid : Point → Bool
  | .clock => false
  | .edge last (some add) => decide (last = add)
  | .edge _ none => false

def Point.used : Point → Bool
  | .clock => true
  | .edge _ _ => false

def Point.number (now : Clock) (p : Point) := Number.ofInt (p.instant now)

def Computed (x : Point) (n : Int) : Prop :=
  match x with
  | .clock => (Epoch.finite n).Valid ∧ DateStatics.Loads 5 "now" (.object 7)
  | .edge last shift => DateExpr.Evaluated DateConstants.expected (literal last shift) n ∧
    Dates.fromNumber (.ofInt n) = some (.finite n)

theorem arithmetic (last shift) : Computed (.edge last shift) (endpoint last shift) := by
  refine ⟨DateExpr.evaluated ?_,DateConstants.representable ?_⟩
  all_goals cases last <;> rcases shift with _|(_|_) <;> kernel_rfl

theorem now_method : DateStatics.Loads 5 "now" (.object 7) := by
  intro call
  exact ⟨_,search_iff.mpr rfl,.data⟩

theorem computed (now : Clock) (p : Point) : Computed p (p.instant now) := by
  cases p with
  | clock => exact ⟨now.valid,now_method⟩
  | edge x d => exact arithmetic x d

def stamp (p : Point) (now : Clock) :=
  if p.invalid then Epoch.invalid else Epoch.finite (p.instant now)

theorem clip (now : Clock) (p : Point) :
    Dates.TimeClip.run (p.number now) = stamp p now := by
  cases p with
  | clock => exact Dates.TimeClip.exact now.valid
  | edge last shift =>
    cases last <;> rcases shift with _|(_|_) <;> rfl

end JsProof.Test262.IntlDateEdge

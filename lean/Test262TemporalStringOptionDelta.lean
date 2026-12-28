import Test262TemporalStringOptionSyntax
import ObjectTemporalExactDifference

/-!
An explicit largest unit leaves the default finest precision intact.
Use a separate judgment for differences rounded to a smallest unit.
In both cases the duration assertions must match all ten fields.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalConstruct (Input Literal)
open Values (Number Text)

open TemporalRound (Point Converted Held Created)
open TemporalTypes (Global TypeErrorInfo)
open TemporalOptions (Clean)
open Rounding (Mode)

variable {p : Program} {a b out : Point} {arg : Option Point} {m : Mode} {u : Text}
  {S : Type} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId} {w t v z : World S}
  {strict : Bool} {s : Sample}

variable {since : Bool} {key : Field} {xs : List Literal} {d : Duration}

def largest (since : Bool) (a b : Point) (u : Text) : Option Duration :=
  (Options.unitName u).bind fun unit => Exact.compute since unit a.payload b.payload

def delta (key : Field) (since : Bool) (m : Mode) (a b : Point) (u : Text)
    (xs : List Literal) :=
  if key = .largestUnit then
    decide (xs.length = 10 ∧ m = .trunc) &&
      (largest since a b u).any (fun d => TemporalHelpers.check (.duration d) .duration xs)
  else TemporalDelta.test since false m a b u xs

inductive Difference (key : Field) (since : Bool) (m : Mode) (a b : Point)
    (u : Text) (xs : List Literal) (d : Duration) : Prop where
  | full {unit} : key = .largestUnit → xs.length = 10 → m = .trunc →
      Options.unitName u = some unit → Exact.Result since unit a.payload b.payload d →
      TemporalHelpers.Matches (.duration d) .duration xs →
      Difference key since m a b u xs d
  | rounded : key ≠ .largestUnit → TemporalDelta.Correct since false m a b u xs d →
      Difference key since m a b u xs d

theorem Difference.valid (h : Difference key since m a b u xs d) : d.valid = true := by
  cases h with
  | full _ _ _ _ cert _ => exact cert.valid
  | rounded _ cert => exact cert.valid

theorem differs (ok : delta key since m a b u xs = true) :
    ∃ d, Difference key since m a b u xs d := by
  unfold delta at ok
  split at ok
  · next top =>
    obtain ⟨settings,out⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨len,mode⟩ := of_decide_eq_true settings
    cases eq : largest since a b u with
    | none => rw [eq] at out; cases out
    | some d =>
      rw [eq] at out
      unfold largest at eq
      obtain ⟨unit,read,compute⟩ := Exact.next eq
      exact ⟨d,.full top len mode read (Exact.computed compute) (TemporalHelpers.matches_check out)⟩
  · next other =>
    obtain ⟨d,proof⟩ := TemporalDelta.correct ok
    exact ⟨d,.rounded other proof⟩

end JsProof.Test262.TemporalStringOption

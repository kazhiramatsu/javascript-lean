import ObjectDateCanonical
import ObjectAssignPlan

/-!
ECMA-262 §21.4.3.2. Year-only and date-only strings denote UTC.
A date-time without a zone uses the local clock. Reconstructing that
clock with Z is justified only in the separate UTC system policy.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Objects.Dates.Reduced
open Values (Text)
open Temporal.Options (ascii)

inductive Form where
  | year
  | day
  | localClock
  deriving Lean.ToExpr

def lexeme : Form → Text → Bool
  | .year,s => (Temporal.ISO.year s).any (fun p => p.2.isEmpty)
  | .day,s => (Temporal.ISO.date s).any (fun p => p.2.isEmpty)
  | .localClock,s => (Temporal.ISO.full true s).any (fun f => decide (f.offset = .absent))

def extend : Form → Text → Text
  | .year,s => s ++ ascii "-01-01T00:00Z"
  | .day,s => s ++ ascii "T00:00Z"
  | .localClock,s => s ++ [90]

def parse (form : Form) (s : Text) :=
  if lexeme form s then Canonical.parse (extend form s) else none

inductive Parsed : Form → Text → Epoch → Prop where
  | year : Temporal.ISO.year s = some (y,[]) →
      Canonical.Parsed (s ++ ascii "-01-01T00:00Z") e → Parsed .year s e
  | day : Temporal.ISO.date s = some (d,[]) →
      Canonical.Parsed (s ++ ascii "T00:00Z") e → Parsed .day s e
  | clock : Temporal.ISO.full true s = some f → f.offset = .absent →
      Canonical.Parsed (s ++ [90]) e → Parsed .localClock s e

theorem parsed {form s e} (ok : parse form s = some e) : Parsed form s e := by
  rw [parse] at ok
  cases allowed : lexeme form s with
  | false => rw [allowed] at ok; cases ok
  | true =>
    rw [ite_eq_left allowed] at ok
    have result := Canonical.parsed ok
    cases form with
    | year =>
      rw [lexeme] at allowed
      cases fact : Temporal.ISO.year s with
      | none => rw [fact] at allowed; cases allowed
      | some pair =>
        rw [fact] at allowed
        obtain ⟨y,t⟩ := pair
        cases t with
        | nil => exact .year fact result
        | cons => cases allowed
    | day =>
      rw [lexeme] at allowed
      cases fact : Temporal.ISO.date s with
      | none => rw [fact] at allowed; cases allowed
      | some pair =>
        rw [fact] at allowed
        obtain ⟨d,t⟩ := pair
        cases t with
        | nil => exact .day fact result
        | cons => cases allowed
    | localClock =>
      rw [lexeme] at allowed
      cases fact : Temporal.ISO.full true s with
      | none => rw [fact] at allowed; cases allowed
      | some f => rw [fact] at allowed; exact .clock fact (of_decide_eq_true allowed) result

theorem Parsed.exec {form s e} (h : Parsed form s e) : parse form s = some e := by
  cases h with
  | year hit c => rw [parse,lexeme,hit]; exact c.exec
  | day hit c => rw [parse,lexeme,hit]; exact c.exec
  | clock got absent c =>
    rw [parse,lexeme,got]
    dsimp only [Option.any]
    rw [ite_eq_left (decide_eq_true absent)]
    exact c.exec

theorem parse_iff {form s e} : parse form s = some e ↔ Parsed form s e := ⟨parsed,Parsed.exec⟩

end JsProof.Objects.Dates.Reduced

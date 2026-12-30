import ObjectTemporalZoneParse
import ObjectTemporalDateSyntax

/-!
AnnotatedTime and the two competing date productions in Temporal
§13.31.3. Compare the entire time and numeric offset, excluding the
annotation list. Use a leap reference year for month-day validity.
Unsupported spellings are outside the relation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.TimeDesignator
open Values (Number Text)

def dropDash : Text → Text
  | 45::xs => xs
  | xs => xs

def asMonthDay (s : Text) : Option Date := do
  let (m,t) ← ISO.two s
  let (d,[]) ← ISO.two (dropDash t) | none
  let md : Date := ⟨1972,m,d⟩
  guard md.valid
  return md

def asYearMonth (s : Text) : Option (Nat × Nat) := do
  let (y,t) ← ISO.digits 4 0 s
  let (m,[]) ← ISO.two (dropDash t) | none
  guard (1 ≤ m ∧ m ≤ 12)
  return (y,m)

def ambiguous (s : Text) := (asMonthDay s).isSome || (asYearMonth s).isSome

def ascii (s : String) : Text := s.toByteArray.data.toList.map UInt8.toNat

def calendar := ascii "[u-ca=iso8601]"

def tailOK (s : Text) : Bool :=
  (["","[UTC]","[-12:00]","[-13:00]","[-14:00]"].map ascii).any fun ann =>
    decide (s = ann ∨ s = ann ++ calendar)

def core (s : Text) := s.takeWhile (· != 91)
def tail (s : Text) := s.dropWhile (· != 91)

def time (s : Text) : Option Time := do
  let (t,rest) ← ISO.clock true s
  let offset ← ISO.offset rest
  guard (offset ≠ .utc)
  return t

inductive Cause where
  | dateOnly | space | overlap
  deriving Lean.ToExpr, DecidableEq

inductive Verdict where
  | bad (c : Cause)
  | ok (time : Time)
  deriving Lean.ToExpr, DecidableEq

theorem leap : asMonthDay (ascii "0229") = some ⟨1972,2,29⟩ := by decide
theorem shortMonth : asMonthDay (ascii "0631") = none := by decide

theorem optionalDash :
    asYearMonth (ascii "202112") = asYearMonth (ascii "2021-12") ∧
    asMonthDay (ascii "1214") = asMonthDay (ascii "12-14") := by decide

theorem wrongMonth : asYearMonth (ascii "202113") = none := by decide
theorem requireAll : asYearMonth (ascii "2020-0101") = none := by decide

theorem inspect (s : Text) : s = core s ++ tail s := by
  exact List.takeWhile_append_dropWhile.symm

end JsProof.Objects.Temporal.TimeDesignator

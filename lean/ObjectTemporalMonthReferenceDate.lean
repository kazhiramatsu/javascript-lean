import ObjectTemporalMonthReferenceFast
import ObjectTemporalRenderFields

/-!
Validate the chosen ISO payload by its epoch day and recover the
source calendar fields from that payload. Reading the reference year
uses the decimal prefix before the first hyphen in the rendered date.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.MonthReference
open Values (Number Text)
open Civil
open CalendarYear (dateAt)

variable {p : Period} {c : Code} {d m : Nat} {day : Int}
variable {xs : List Period} {s : Civil.System}
variable {v : Date}

def digits (v : Date) :=
  let first := (Render.date v).takeWhile (· != 45)
  first.foldl (fun (a : Nat) n => a * 10 + (n-48)) 0

def valid (v : Date) (day : Int) :=
  v.valid && (Payload.monthDay v).valid &&
    decide (v.epochDays = day ∧ 1900 ≤ v.year ∧ v.year ≤ 2035 ∧ v.year = (digits v : Int))

def date (xs : List Period) (c : Code) (d : Nat) : Option Date :=
  match quick xs c d with
  | none => none
  | some n =>
    let v := dateAt n
    if valid v n then some v else none

structure Chosen (s : Civil.System) (xs : List Period) (c : Code) (d : Nat) (v : Date) : Prop where
  full : Complete s xs
  best : Best xs c d v.epochDays
  stored : (Payload.monthDay v).valid
  year : 1900 ≤ v.year ∧ v.year ≤ 2035
  read : v.year = (digits v : Int)
  located : ∃ p ∈ xs, s.plan p.year = some p.data ∧
    ∃ m, p.data.atDay v.epochDays = some (m,d) ∧ p.data.code m = c

theorem chosen (full : Complete s xs) (ok : date xs c d = some v) : Chosen s xs c d v := by
  unfold date at ok
  cases e : quick xs c d with
  | none => rw [e] at ok; cases ok
  | some n =>
    rw [e] at ok
    dsimp only at ok
    split at ok
    · rename_i good
      cases ok
      rw [valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at good
      have best := optimal e
      refine ⟨full,by rw [good.2.1]; exact best,good.1.2,
        ⟨good.2.2.1,good.2.2.2.1⟩,good.2.2.2.2,?_⟩
      obtain ⟨p,mem,m,_,_,code,existsDay,_,_,atDay⟩ := best.1
      obtain ⟨_,_,coverage⟩ := full
      refine ⟨p,mem,(belongs coverage mem).1,m,?_,code⟩
      rw [good.2.1,← atDay]
      exact fits_back existsDay
    · cases ok

theorem exactDate (full : Complete s xs) (ok : date xs c d = some v) {b : Int}
    (other : Candidate xs c d b) (early : b < pivot) :
    v.epochDays < pivot ∧ b ≤ v.epochDays := ((chosen full ok).best.2 b other).1 early

theorem fallback (full : Complete s xs) (ok : date xs c d = some v)
    (late : pivot ≤ v.epochDays) {b : Int} (other : Candidate xs c d b) :
    pivot ≤ b ∧ v.epochDays ≤ b := ((chosen full ok).best.2 b other).2 late

end JsProof.Objects.Temporal.MonthReference

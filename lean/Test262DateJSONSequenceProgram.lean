import Test262DateJSONSequenceExecution

/-! A combined judgment ties initial intrinsics to the invalid Date branch and every subsequent generic receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateJSONSequence
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V str flag num ascii)
open Dates.CallNow (Reading)

structure Program where
  prologue : Header
  statements : List Statement
  deriving Lean.ToExpr

def check (p : Program) := p.prologue.check && (run output p.statements).isSome

def Verified (p : Program) : Prop :=
  Compared p.prologue ∧ ∃ t, History output p.statements t

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨early,late⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨header early,?_⟩
  cases h : run output p.statements with
  | some t => exact ⟨t,finished h⟩
  | none => rw [h] at late; cases late

theorem continued {h m t : H} {xs ys : List Statement} (a : run h xs = some m)
    (b : run m ys = some t) : run h (xs ++ ys) = some t := by
  induction xs generalizing h with
  | nil => cases a; exact b
  | cons s ss ih =>
    obtain ⟨u,first,tail⟩ := Assign.bind_some_iff.mp a
    rw [List.cons_append,run,first]
    exact ih tail

theorem combined {p : Program} {xs : List Statement} {t : H}
    (ok : p.prologue.check = true) (eq : p.statements = xs)
    (steps : run output xs = some t) : check p = true := by
  unfold check
  rw [ok,eq,steps]
  rfl

end JsProof.Test262.DateJSONSequence

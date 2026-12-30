import ObjectTemporalMonthCapWidth

/-!
For numeric months resolve the calendar code in the supplied year
before looking up its reference date. A boundary proof covers the
successful call, the constrained call and rejection of the next day.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.MonthCap
open Values (Number Text)
open Civil CalendarMonth
open MonthReference (Period Chosen Complete)

variable {s : Civil.System} {c : Code} {d m : Nat} {y : Int}
  {xs : List Period} {v : Date}

def byMonth (s : Civil.System) (y : Int) (m d : Nat) (c : Code) :=
  match s.plan y with
  | none => false
  | some z => (Place.mk y m d).fits z && decide (z.code m = c)

def Ordinal (s : Civil.System) (y : Int) (m d : Nat) (c : Code) : Prop :=
  ∃ z, s.plan y = some z ∧ (Place.mk y m d).fits z ∧ z.code m = c ∧
    z.atDay (z.local m d) = some (m,d)

theorem ordinal (hit : byMonth s y m d c) : Ordinal s y m d c := by
  unfold byMonth at hit
  split at hit
  · cases hit
  · rename_i z source
    rw [Bool.and_eq_true,decide_eq_true_eq] at hit
    exact ⟨z,source,hit.1,hit.2,fits_back (p:=⟨y,m,d⟩) hit.1⟩

structure Resolution (s : Civil.System) (xs : List Period) (c : Code)
    (d : Nat) (y : Int) (v : Date) : Prop where
  chosen : Chosen s xs c d v
  reference : v.year = y
  rendered : (MonthReference.digits v : Int) = y

def resolve (xs : List Period) (c : Code) (d : Nat) (y : Int) : Option Date := do
  let v ← MonthReference.date xs c d
  guard (v.year = y)
  return v

theorem resolved (full : Complete s xs) (ok : resolve xs c d y = some v) :
    Resolution s xs c d y v := by
  unfold resolve at ok
  cases h : MonthReference.date xs c d with
  | none => rw [h] at ok; cases ok
  | some a =>
    rw [h] at ok
    change (guard (f:=Option) (a.year = y) >>= fun _ => some a) = some v at ok
    unfold guard at ok
    split at ok
    · rename_i eq
      cases ok
      have best := MonthReference.chosen full h
      exact ⟨best,eq,best.read.symm.trans eq⟩
    · cases ok

structure Boundary (s : Civil.System) (xs : List Period) (c : Code)
    (d : Nat) (y : Int) (v : Date) : Prop where
  accepted : Resolution s xs c d y v
  constrained : Last s c d
  rejected : ¬ Happens s c (d+1)

theorem boundary (accepted : Resolution s xs c d y v) (eq : d = cap s c) :
    Boundary s xs c d y v := by
  have top := last accepted.chosen eq
  exact ⟨accepted,top,top.2 (d+1) (Nat.lt_succ_self _)⟩

end JsProof.Objects.Temporal.MonthCap

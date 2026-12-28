import Test262RegExpMatchTrace

/-! The borrowed @@matchAll algorithm runs once before any assertion
is consulted. Its returned iterator is never advanced in this profile.
Counter and array assertions observe the resulting heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpMatchOrder
open Objects
open Values (Datum Number)
open StringScripts (World)
open RegExpExecArguments (Saw saw)
open RegExpMatch (resolve resolved loan)

structure Expected where
  internal : Datum
  length : Datum
  values : List (Nat × Datum)
  deriving Lean.ToExpr

structure Program where
  source : Actions
  expected : Expected
  deriving Lean.ToExpr

def checkEntries (l : Log) (h : World) : List (Nat × Datum) → Bool
  | [] => true
  | (i,d) :: xs =>
    RegExpExecArguments.read h l.id (Assign.indexKey i) d && checkEntries l h xs

inductive Entries (l : Log) (h : World) : List (Nat × Datum) → Prop where
  | nil : Entries l h []
  | cons : Saw h l.id (Assign.indexKey i) d → Entries l h xs → Entries l h ((i,d) :: xs)

theorem entries (ok : checkEntries l h xs = true) : Entries l h xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨i,d⟩ := x
    obtain ⟨hit,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .cons (saw hit) (ih rest)

def count (h : World) := Datum.number (Number.ofNat (h.extra.count "called"))

def checkResult (l : Log) (h : World) (x : Expected) :=
  (Harness.same x.internal (count h) &&
    RegExpExecArguments.read h l.id Assign.lengthKey x.length) && checkEntries l h x.values

def Observed (l : Log) (h : World) (x : Expected) :=
  Harness.same x.internal (count h) = true ∧ Saw h l.id Assign.lengthKey x.length ∧
    Entries l h x.values

theorem observed (ok : checkResult l h x = true) : Observed l h x := by
  obtain ⟨both,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨internal,length⟩ := Bool.and_eq_true_iff.mp both
  exact ⟨internal,saw length,entries rest⟩

def execute (x : Actions) : Option (Context × RegExpMatchAll.Result × World) := do
  let (c,h) ← setup x
  if resolve h loan then
    let (.normal result,t) ← RegExpMatchAll.run (ops c x) h
      (.object c.receiver) (.object c.argument) | none
    return (c,result,t)
  else none

def Invoked (x : Actions) (c : Context) (q : RegExpMatchAll.Result) (t : World) :=
  ∃ h, setup x = some (c,h) ∧ RegExpMatch.Resolved h loan ∧
    RegExpMatchAll.Applied (ops c x) h (.object c.receiver) (.object c.argument) (.normal q,t)

theorem invoked (ok : execute x = some (c,q,t)) : Invoked x c q t := by
  unfold execute at ok
  cases start : setup x with
  | none => rw [start] at ok;cases ok
  | some p =>
    obtain ⟨z,h⟩ := p
    rw [start] at ok
    dsimp only [Bind.bind,Option.bind] at ok
    have rest := ok
    split at rest
    next yes =>
      cases hit : RegExpMatchAll.run (ops z x) h (.object z.receiver) (.object z.argument) with
      | none => rw [hit] at rest;cases rest
      | some rsp =>
        obtain ⟨response,u⟩ := rsp
        rw [hit] at rest
        cases response with
        | normal =>
          cases rest
          exact ⟨h,start,resolved yes,RegExpMatchAll.run_iff.mp hit⟩
        | typeError | throwValue => cases rest
    next => cases rest

def check (p : Program) :=
  match execute p.source with
  | some (c,_,h) => checkResult c.log h p.expected
  | none => false

def Verified (p : Program) :=
  ∃ c q t, Invoked p.source c q t ∧ Observed c.log t p.expected

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next hit => exact ⟨_,_,_,invoked hit,observed ok⟩
  next => cases ok

end JsProof.Test262.RegExpMatchOrder

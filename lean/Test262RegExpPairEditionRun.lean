import Test262RegExpPairEditionObserve

/-! An assertion failure stops the Script before later declarations
are evaluated. A normal row transfers its complete heap to the next
fresh literal. Both runs share the parsed body and the initial realm. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPairEdition
open StringScripts (World)
open Objects
open RegExpUnicode (Edition)

structure Row where
  input : Input
  goals : List Goal
  deriving Lean.ToExpr

abbrev Program := List Row

def assertions (r : Reply) : List Goal → Option Verdict
  | [] => some .pass
  | g :: more => do
    match ← inspect r g with
    | .pass => assertions r more
    | .mismatch a b => return .mismatch a b

inductive Assertions (r : Reply) : List Goal → Verdict → Prop where
  | nil : Assertions r [] .pass
  | pass : Observed r g .pass → Assertions r more v → Assertions r (g :: more) v
  | fail : Observed r g (.mismatch a b) → Assertions r (g :: more) (.mismatch a b)

theorem asserted (ok : assertions r gs = some v) : Assertions r gs v := by
  induction gs with
  | nil => cases ok;exact .nil
  | cons g rest ih =>
    rw [assertions] at ok
    obtain ⟨result,read,done⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | pass => exact .pass (observed read) (ih done)
    | mismatch => cases done;exact .fail (observed read)

theorem unequal_at (ok : Assertions r gs (.mismatch a b)) : Harness.same a b = false := by
  generalize status : Verdict.mismatch a b = v at ok
  induction ok with
  | nil => cases status
  | pass _ _ ih => exact ih status
  | fail hit => cases status;exact unequal hit

def run (book : Edition) : World → Program → Option Verdict
  | _,[] => some .pass
  | h,row :: more => do
    let r ← invoke book row.input h
    match ← assertions r row.goals with
    | .pass => run book r.heap more
    | .mismatch a b => return .mismatch a b

inductive Ran (book : Edition) : World → Program → Verdict → Prop where
  | nil : Ran book h [] .pass
  | pass : {row : Row} → InvokedAt book row.input h r → Assertions r row.goals .pass →
      Ran book r.heap more v → Ran book h (row :: more) v
  | fail : {row : Row} → InvokedAt book row.input h r → Assertions r row.goals (.mismatch a b) →
      Ran book h (row :: more) (.mismatch a b)

theorem ran (ok : run book h body = some v) : Ran book h body v := by
  induction body generalizing h with
  | nil => cases ok;exact .nil
  | cons row rest ih =>
    rw [run] at ok
    obtain ⟨r,called,next⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨result,read,done⟩ := Assign.bind_some_iff.mp next
    cases result with
    | pass => exact .pass (invoked called) (asserted read) (ih done)
    | mismatch => cases done;exact .fail (invoked called) (asserted read)

theorem witnessed_failure (hit : Ran book h p (.mismatch a b)) : Harness.same a b = false := by
  generalize status : Verdict.mismatch a b = v at hit
  induction hit with
  | nil => cases status
  | pass _ _ _ ih => exact ih status
  | fail _ bad => cases status;exact unequal_at bad

abbrev initial := RegExpUnicodeExec.initial

def check (p : Program) : Bool :=
  match run .ecma2025 initial p,run .pairStart initial p with
  | some (.mismatch _ _),some .pass => true
  | _,_ => false

def Verified (p : Program) :=
  (∃ a b, Ran .ecma2025 initial p (.mismatch a b) ∧ Harness.same a b = false) ∧
    Ran .pairStart initial p .pass

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next a b older later =>
    have old := ran older
    exact ⟨⟨a,b,old,witnessed_failure old⟩,ran later⟩
  next => cases ok

end JsProof.Test262.RegExpPairEdition

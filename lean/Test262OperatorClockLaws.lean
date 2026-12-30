import Test262OperatorClockRun

/-!
Normal execution requires strict string equality. Stabilizing the epoch representation within a trial suffices. A separate statement characterizes unequal displays.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorClock
set_option maxHeartbeats 1800000
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key str flag num ascii)
open BinaryScript (Call State World record)

theorem retained (r : Row) :
    ∃ w, r.endHeap = some w ∧ BinaryScript.lookup w "date" = some date ∧
      w.node nowId = some receiver ∧ w.extra.calls = r.history := by
  cases r with
  | twice => exact ⟨_,rfl,rfl,rfl,rfl⟩
  | suffix a expected =>
    cases a <;> exact ⟨_,rfl,rfl,rfl,rfl⟩

structure Passed (s t : Text) (r : Row) : Prop where
  normal : ∃ v w, run s t r = some (v,v,w) ∧ BinaryScript.lookup w "date" = some date ∧
    w.node nowId = some receiver ∧ w.extra.calls = r.history

theorem success (s t : Text) (r : Row) :
    Passed s t r ↔ s ++ r.units s = t ++ r.want t := by
  obtain ⟨w,hw,a,b,c⟩ := retained r
  have step := projected s t r
  rw [hw] at step
  constructor
  · intro ok
    obtain ⟨v,u,got,_⟩ := ok.normal
    rw [step] at got
    have eq := Option.some.inj got
    have left := congrArg Prod.fst eq
    have right := congrArg (fun p => p.2.1) eq
    exact Datum.text.inj (Objects.Value.primitive.inj (left.trans right.symm))
  · intro same
    rw [same] at step
    exact ⟨_,w,step,a,b,c⟩

def Row.check : Row → Bool
  | .twice => true
  | .suffix a t => decide (a.units = t)

theorem check_iff (r : Row) (s : Text) : r.check = true ↔ Passed s s r := by
  rw [success]
  cases r with
  | twice => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | suffix a t =>
    rw [Row.check,decide_eq_true_eq]
    exact ⟨fun e => congrArg (s ++ ·) e,fun e => List.append_cancel_left e⟩

theorem equal_initial {a b d : Text} (eq : a ++ d = b ++ d) : a = b := by
  have len := congrArg List.length eq
  rw [List.length_append,List.length_append] at len
  have same := Nat.add_right_cancel len
  clear len
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => cases same
  | cons u us ih =>
    cases b with
    | nil => cases same
    | cons v vs =>
      have pair := List.cons.inj eq
      rw [pair.1,ih pair.2 (Nat.succ.inj same)]

-- The counterexample applies to any two distinct representable epoch
-- spellings, including a changed timezone name with a fixed UTC offset.
theorem changed {s t : Text} (neq : s ≠ t) :
    ¬ Passed s t (.suffix .zero (ascii "0")) := by
  intro ok
  exact neq (equal_initial ((success _ _ _).mp ok))

def approved : Program → Bool
  | [] => true
  | r::rs => r.check && approved rs

-- The host may choose a different spelling in every independent trial.
inductive Executes (display : Nat → Text) : Nat → Program → Prop
  | done : Executes display i []
  | step : Passed (display i) (display i) r →
      Executes display (i+1) rs → Executes display i (r::rs)

theorem exact_run (display : Nat → Text) (i : Nat) (p : Program) :
    approved p = true ↔ Executes display i p := by
  induction p generalizing i with
  | nil => exact ⟨fun _ => .done,fun _ => rfl⟩
  | cons r rs ih =>
    rw [approved,Bool.and_eq_true,check_iff r (display i),ih (i+1)]
    constructor
    · exact fun h => .step h.1 h.2
    · intro ok
      cases ok with
      | step a b => exact ⟨a,b⟩

def Runs (p : Program) := ∀ display, Executes display 0 p

theorem approved_iff {p} : approved p = true ↔ Runs p :=
  ⟨fun ok display => (exact_run display 0 p).mp ok,
   fun run => (exact_run (fun _ => []) 0 p).mpr (run _)⟩

end JsProof.Test262.OperatorClock

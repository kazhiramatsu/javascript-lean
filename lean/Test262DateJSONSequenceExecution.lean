import Test262DateJSONSequenceChecks

/-! All assignments, flag checks and method calls run in the heap left by the previous statement. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateJSONSequence
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V str flag num ascii)
open Dates.CallNow (Reading)

inductive Statement where
  | clear
  | declareAsserted
  | checkCalled (wanted : Bool)
  | checkAsserted (wanted : Bool)
  | borrowed (r : Receiver) (p : Claim)
  | capture
  deriving Lean.ToExpr

def observe (h : H) (x : Datum) (b : Bool) :=
  if same x (.flag b) then some h else none

theorem observed {h b x t} (ok : observe h x b = some t) :
    Harness.Returns (some true) x (.flag b) ∧ h = t := by
  unfold observe at ok
  split at ok
  · next good => cases ok; exact ⟨compared good,rfl⟩
  · cases ok

def step (h : H) : Statement → Option H
  | .clear => some (called h false)
  | .declareAsserted => some (asserted h false)
  | .checkCalled b => observe h h.extra.called b
  | .checkAsserted b => observe h h.extra.asserted b
  | .borrowed r c => issue h r c
  | .capture => do issue (← setup h) .named .identity

inductive Step (h : H) : Statement → H → Prop where
  | clear : Step h .clear (called h false)
  | declareAsserted : Step h .declareAsserted (asserted h false)
  | checkCalled : Harness.Returns (some true) h.extra.called (.flag b) → Step h (.checkCalled b) h
  | checkAsserted : Harness.Returns (some true) h.extra.asserted (.flag b) → Step h (.checkAsserted b) h
  | borrowed : Issued h r c t → Step h (.borrowed r c) t
  | capture : Setup h m → Issued m .named .identity t → Step h .capture t

theorem stepped {h s t} (ok : step h s = some t) : Step h s t := by
  cases s with
  | clear => cases ok; exact .clear
  | declareAsserted => cases ok; exact .declareAsserted
  | checkCalled => obtain ⟨eq,rfl⟩ := observed ok; exact .checkCalled eq
  | checkAsserted => obtain ⟨eq,rfl⟩ := observed ok; exact .checkAsserted eq
  | borrowed => exact .borrowed (issued ok)
  | capture =>
    obtain ⟨m,same,result⟩ := Assign.bind_some_iff.mp ok
    exact .capture (prepared same) (issued result)

def run : H → List Statement → Option H
  | h,[] => some h
  | h,s::ss => do run (← step h s) ss

inductive History : H → List Statement → H → Prop where
  | nil : History h [] h
  | next : Step h s m → History m ss t → History h (s::ss) t

theorem finished {h ss t} (ok : run h ss = some t) : History h ss t := by
  induction ss generalizing h with
  | nil => cases ok; exact .nil
  | cons s ss ih =>
    obtain ⟨m,first,tail⟩ := Assign.bind_some_iff.mp ok
    exact .next (stepped first) (ih tail)

end JsProof.Test262.DateJSONSequence

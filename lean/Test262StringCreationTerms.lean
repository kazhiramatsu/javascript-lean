import Test262StringCreationRun

/-! Consecutive calls share one heap. The single local binding,
when present, is observed only by the tests following each write.
A failed assertion is rejected before diagnostic formatting. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringCreation
open Objects
open StringScripts (World)

inductive Expect where
  | checks (first : Test) (more : List Test)
  | typeError
  deriving Lean.ToExpr

structure Row where
  call : Invocation
  expected : Expect
  deriving Lean.ToExpr

abbrev Program := List Row

def inspect (v : Objects.Value) (h : World) : List Test → Option World
  | [] => some h
  | x :: xs => (observe h v x).bind fun t => inspect v t xs

inductive Inspected (v : Objects.Value) : World → List Test → World → Prop where
  | nil : Inspected v h [] h
  | cons : observe h v x = some t → Inspected v t xs u → Inspected v h (x :: xs) u

theorem inspect_iff : inspect v h xs = some t ↔ Inspected v h xs t := by
  constructor
  · intro ok
    induction xs generalizing h with
    | nil => cases ok; exact .nil
    | cons x xs ih =>
      obtain ⟨u,first,rest⟩ := Assign.bind_some_iff.mp ok
      exact .cons first (ih rest)
  · intro steps
    induction steps with
    | nil => rfl
    | cons one _ ih => rw [inspect,one,Option.bind_some]; exact ih

def execute (h : World) : Program → Option World
  | [] => some h
  | ⟨call,expected⟩ :: rest => do
    let (c,t) ← invoke h call
    match expected,c with
    | .typeError,.typeError => execute t rest
    | .checks a bs,.normal v => execute (← inspect v t (a :: bs)) rest
    | _,_ => none

inductive Runs : World → Program → World → Prop where
  | nil : Runs h [] h
  | caught : Invoked h call (.typeError,t) →
      Runs t rest w → Runs h (⟨call,.typeError⟩ :: rest) w
  | normal : Invoked h call (.normal v,t) → Inspected v t (a :: bs) u →
      Runs u rest w → Runs h (⟨call,.checks a bs⟩ :: rest) w

theorem execute_iff : execute h p = some t ↔ Runs h p t := by
  constructor
  · intro yes
    induction p generalizing h with
    | nil => cases yes;exact .nil
    | cons row rest ih =>
      obtain ⟨call,expected⟩ := row
      obtain ⟨⟨c,u⟩,ran,remaining⟩ := Assign.bind_some_iff.mp yes
      cases expected with
      | typeError =>
        cases c with
        | normal | throwValue => cases remaining
        | typeError => exact .caught (invoke_iff.mp ran) (ih remaining)
      | checks a bs =>
        cases c with
        | typeError | throwValue => cases remaining
        | normal v =>
          obtain ⟨w,all,next⟩ := Assign.bind_some_iff.mp remaining
          exact .normal (invoke_iff.mp ran) (inspect_iff.mp all) (ih next)
  · intro steps
    induction steps with
    | nil => rfl
    | caught run _ ih => rw [execute,invoke_iff.mpr run];exact ih
    | @normal h call v t a bs u rest w run all _ ih =>
      rw [execute,invoke_iff.mpr run]
      change (inspect v t (a :: bs)).bind (fun q => execute q rest) = _
      rw [inspect_iff.mpr all]
      exact ih

def Verified (p : Program) := ∃ h, Runs initial p h
def check (p : Program) := (execute initial p).isSome

theorem verified (ok : check p = true) : Verified p := by
  cases steps : execute initial p with
  | none => rw [check,steps] at ok;cases ok
  | some t => exact ⟨t,execute_iff.mp steps⟩

theorem complete (good : Verified p) : check p = true := by
  obtain ⟨_,steps⟩ := good
  rw [check,execute_iff.mpr steps];rfl

end JsProof.Test262.StringCreation

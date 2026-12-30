import Test262HarnessVerifyCatch

/-!
A successful trace contains an actual helper outcome for every call.
The ordinary object store and the assertion realm are threaded through
each step. The diagnostic program is a single protected call. Other
programs carry the assertion heap across successive assert.throws calls.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessVerify
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (Read)
open HarnessProbe (asValue)
open HarnessArray (Decision)
open TryCatch (World)
open DescriptorScripts (readKey)

structure Assertion where
  call : Call
  expect : Expect
  deriving Lean.ToExpr

structure Program where
  setup : Setup
  assertions : List Assertion
  deriving Lean.ToExpr

abbrev State := Store × World

def check (strict : Bool) (s : State) (a : Assertion) : Option State := do
  let (r,h) ← invoke s.1 a.call
  let u ← accept strict s.2 a.expect r
  return (h,u)

def Step (strict : Bool) (s : State) (a : Assertion) (t : State) :=
  ∃ r, invoke s.1 a.call = some (r,t.1) ∧ Observed strict s.2 t.2 a.expect r

theorem step_sound {strict s a t} (ok : check strict s a = some t) : Step strict s a t := by
  unfold check at ok
  obtain ⟨⟨r,h⟩,call,rest⟩ := unpack ok
  obtain ⟨u,pass,eq⟩ := unpack rest
  cases eq
  exact ⟨r,call,observed pass⟩

def run (strict : Bool) (s : State) : List Assertion → Option State
  | [] => some s
  | a::as => do run strict (← check strict s a) as

inductive Trace (strict : Bool) : State → List Assertion → State → Prop where
  | endHere : Trace strict s [] s
  | step : Step strict s a t → Trace strict t as u → Trace strict s (a::as) u

theorem traced {strict s as u} (ok : run strict s as = some u) : Trace strict s as u := by
  induction as generalizing s with
  | nil => cases ok; exact .endHere
  | cons a as ih =>
    rw [run] at ok
    obtain ⟨t,first,rest⟩ := unpack ok
    exact .step (step_sound first) (ih rest)

def execute (strict : Bool) (p : Program) : Option State := do
  let h ← start p.setup
  run strict (h,HarnessSelf.initial) p.assertions

def approved (p : Program) : Bool :=
  !p.assertions.isEmpty && (execute false p).isSome && (execute true p).isSome

def Executed (strict : Bool) (p : Program) :=
  p.assertions.isEmpty = false ∧ ∃ h u, start p.setup = some h ∧
    Trace strict (h,HarnessSelf.initial) p.assertions u

theorem sound {p} (ok : approved p = true) (strict : Bool) : Executed strict p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true] at ok
  have notEmpty : p.assertions.isEmpty = false := by
    have test := ok.1.1
    cases e : p.assertions.isEmpty with
    | false => rfl
    | true => rw [e] at test; cases test
  have yes : (execute strict p).isSome = true := by
    cases strict
    · exact ok.1.2
    · exact ok.2
  cases eq : execute strict p with
  | none => rw [eq] at yes; cases yes
  | some u =>
    unfold execute at eq
    obtain ⟨h,init,rest⟩ := unpack eq
    exact ⟨notEmpty,h,u,init,traced rest⟩

end JsProof.Test262.HarnessVerify

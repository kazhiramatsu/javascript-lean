import Test262KeyedExtrasInvalid

/-!
Helper and host-policy profiles are disjoint. The dynamic-source
route is restricted to a single empty constructor and explicitly
quantifies over permitted host policies.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedExtras
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Insert (Owner)
open KeyedTable (Brand Leaf Base Reply)
open ObjectBox (World)

open KeyedRequest (State Cmd)
open Keyed (Entry)

def runProgram : Program → Option Unit
  | .order p => order p
  | .capture p => capture p
  | .functionCalls code => forms code
  | .invalid p => invalid p

def Satisfied : Program → Prop
  | .order p => Ordered p
  | .capture p => Captured p
  | .functionCalls code => Generated code
  | .invalid p => Disallowed p

def Program.accept (use : Use) (p : Program) := decide (p.modeFor = use) && (runProgram p).isSome

def Program.both := Program.accept .bare
def Program.dynamic := Program.accept .dynamic
def Program.helpers := Program.accept .arrays

def Passed (use : Use) (p : Program) := p.modeFor = use ∧ Satisfied p

variable {use other : Use} {p : Program}

theorem satisfied (ok : runProgram p = some ()) : Satisfied p := by
  cases p with
  | order => exact order_iff.mp ok
  | capture => exact capture_iff.mp ok
  | functionCalls => exact forms_sound ok
  | invalid => exact invalid_sound ok

theorem accept_sound (ok : p.accept use = true) : Passed use p := by
  obtain ⟨profile,ran⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true profile,satisfied ?_⟩
  cases step : runProgram p with
  | none => rw [step] at ran;cases ran
  | some v => cases v;rfl

theorem modes_disjoint (a : Passed use p) (b : Passed other p) : use = other := a.1.symm.trans b.1

def Pass (use : Use) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed use p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept use = true) (mode : Bool) : Pass use mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,accept_sound checked⟩
end JsProof.Test262.KeyedExtras

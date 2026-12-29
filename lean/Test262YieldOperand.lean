import Test262YieldOperandRead

/-!
The with body is specific to sloppy Script. Both other programs
are interpreted under each mode separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldOperand
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorControl (Flow)
open GeneratorMethod (Reply)
open GeneratorMeta (ascii)


def valid (strict : Bool) (p : Program) :=
  match execute strict p.body p.expected.length with
  | some (items,_) => decide (items = p.expected)
  | _ => false

def verify (p : Program) := !p.body.sloppy && valid false p && valid true p

def verifyWith (p : Program) := p.body.sloppy && valid false p

def Passed (strict : Bool) (p : Program) :=
  ∃ s t, initial strict p.body = some s ∧ Ran p.body s p.expected t

theorem checked {strict p} (ok : valid strict p = true) : Passed strict p := by
  rw [valid] at ok
  cases eq : execute strict p.body p.expected.length with
  | none => rw [eq] at ok;cases ok
  | some result =>
    obtain ⟨xs,t⟩ := result
    rw [eq] at ok
    have same : xs = p.expected := of_decide_eq_true ok
    subst xs
    obtain ⟨s,begun,done⟩ := unpack eq
    exact ⟨s,t,begun,ran done⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed strict p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify p = true) (mode : Bool) : Pass mode (script mode src) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
  refine ⟨_,_,lexedWith lexAll bind comment lex mode,read,?_⟩
  cases mode with
  | false => exact checked (Bool.and_eq_true_iff.mp a).2
  | true => exact checked b

theorem passWith {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verifyWith p = true) : Pass false (script false src) :=
  ⟨_,_,lexedWith lexAll bind comment lex false,read,checked (Bool.and_eq_true_iff.mp yes).2⟩

end JsProof.Test262.YieldOperand

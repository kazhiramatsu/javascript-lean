import Test262DeleteFinalPrevent
import Test262DeleteFinalRegExp

/-!
Two concrete heap executions and one universal strict loop judgment.
The construction-only test has no assertions beyond normal completion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteFinal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Program.check (strict : Bool) : Program → Bool
  | .prevent x y z => (Prevent.run strict x y z).isSome
  | .constructorLength => (Length.run strict).isSome
  | .names .. => strict

def Program.both (p : Program) := p.check false && p.check true
def Program.sloppy (p : Program) := p.check false && !p.check true
def Program.strictOnly (p : Program) := p.check true && !p.check false

def Passed (strict : Bool) : Program → Prop
  | .prevent x y z => Prevent.Verified strict x y z
  | .constructorLength => Length.Verified strict
  | .names skip marker => Walked strict skip marker

variable {strict : Bool} {p : Program}

theorem check_iff : p.check strict = true ↔ Passed strict p := by
  cases p with
  | prevent => exact Prevent.checked _ _ _ _
  | constructorLength => exact Length.checked strict
  | names => exact walked_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check strict = true) : Pass strict (script strict src) := by
  have ok := check_iff.mp checked
  exact ⟨ts,p,lexedWith lexAll bind comment lex strict,read,ok⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  rw [Program.both,Bool.and_eq_true] at checked
  cases mode with
  | false => exact pass bind comment lex read checked.1
  | true => exact pass bind comment lex read checked.2

theorem passSloppy {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.sloppy = true) : Pass false (script false src) := by
  rw [Program.sloppy,Bool.and_eq_true] at checked
  exact pass bind comment lex read checked.1

theorem passStrict {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.strictOnly = true) : Pass true (script true src) := by
  rw [Program.strictOnly,Bool.and_eq_true] at checked
  exact pass bind comment lex read checked.1
end JsProof.Test262.DeleteFinal

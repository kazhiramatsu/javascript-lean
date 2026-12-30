import Test262UsingSyntaxRead
import Test262UsingSyntaxSplit
import Test262UsingSyntaxIndex
import Test262CompletionsValue
import Test262Reflexivity

/-!
A split declaration is a pair of expressions only in sloppy code with the required var bindings. The indexed form has no strict-mode restriction. Keep the actual Script result, including the null produced by assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingSyntax
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def run (p : Program) : Option Queue :=
  match p.trial with
  | .split v w => split p.async v w
  | .index => index p.async

def Ran (p : Program) (q : Queue) : Prop :=
  match p.trial with
  | .split v w => Split p.async v w q
  | .index => Indexed p.async q

theorem ran {p q} (ok : run p = some q) : Ran p q := by
  rw [run] at ok
  rw [Ran]
  cases c : p.trial <;> rw [c] at ok
  · exact split_ok ok
  · exact indexed ok

def verify (helpers sloppy : Bool) (p : Program) :=
  decide (p.async = helpers) && decide (p.trial.sloppy = sloppy) && (run p).isSome

open Completions (append returned empty undefined)

def body (p : Program) : Completions.Completion :=
  if p.async then undefined else
  match p.trial with
  | .split v _ => append (append (append undefined (returned (.text v))) undefined) empty
  | .index => append empty (returned .null)

def result (p : Program) : V :=
  if p.async then .undef else
  match p.trial with
  | .split .. => .undef
  | .index => .primitive .null

def directive (b : Bool) := if b then returned (.text (GeneratorMeta.ascii "use strict")) else empty

theorem script_result (p : Program) (mode : Bool) :
    (Objects.Value.primitive (append (directive mode) (body p)).asValue.datum) = result p := by
  cases p with
  | mk a c => cases a <;> cases c <;> cases mode <;> rfl

structure Passed (helpers sloppy : Bool) (p : Program) : Prop where
  harness : p.async = helpers
  restricted : p.trial.sloppy = sloppy
  effects : ∃ q, Ran p q
  completion : ∀ mode, Objects.Value.primitive (append (directive mode) (body p)).asValue.datum = result p

theorem verified {helpers sloppy p} (ok : verify helpers sloppy p = true) : Passed helpers sloppy p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  cases eq : run p with
  | none => have e := ok.2; rw [eq] at e; cases e
  | some q => exact ⟨ok.1.1,ok.1.2,⟨q,ran eq⟩,script_result p⟩

def Pass (helpers sloppy : Bool) (strict : Bool) (effective : String) : Prop :=
  (sloppy = true → strict = false) ∧
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers sloppy p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {helpers : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify helpers false p = true) (mode : Bool) : Pass helpers false mode (script mode src) :=
  ⟨fun h => False.elim (Bool.false_ne_true h),_,_,lexedWith lexAll bind comment lex mode,
    read,verified yes⟩

theorem passSloppy {src header body : String} {ts : Tokens} {p : Program} {helpers : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify helpers true p = true) : Pass helpers true false (script false src) :=
  ⟨fun _ => rfl,_,_,lexedWith lexAll bind comment lex false,read,verified yes⟩

end JsProof.Test262.UsingSyntax

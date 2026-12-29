import Test262IteratorZipResultRead
import Test262IteratorZipResultRun
import Test262Reflexivity

/-!
Exact transcripts for all three modes. The proof interface separates
the three executions to bound the kernel's normalization memory.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipResult
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open IteratorZipRows (iteratorMethod arrayConstructor)

def short := ascii "shortest"
def long := ascii "longest"
def strictMode := ascii "strict"

def verify (p : Program) : Bool :=
  decide (p.modes = [short,long,strictMode]) &&
    check p short && check p long && check p strictMode

def Passed (p : Program) : Prop :=
  IteratorDraft.Installed (IteratorZip.method p.keyed) ∧ p.modes = [short,long,strictMode] ∧
    ∀ mode ∈ p.modes, Produced p mode

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  have shape := of_decide_eq_true ok.1.1.1
  refine ⟨IteratorDraft.installed _,shape,?_⟩
  rw [shape]
  intro mode seen
  cases seen with
  | head => exact checked ok.1.1.2
  | tail _ seen =>
    cases seen with
    | head => exact checked ok.1.2
    | tail _ seen =>
      cases seen with
      | head => exact checked ok.2
      | tail _ impossible => cases impossible

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (modes : decide (p.modes = [short,long,strictMode]) = true)
    (a : check p short = true) (b : check p long = true) (c : check p strictMode = true)
    (mode : Bool) : Pass mode (script mode src) := by
  refine ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified ?_⟩
  rw [verify,modes,a,b,c]
  rfl

end JsProof.Test262.IteratorZipResult

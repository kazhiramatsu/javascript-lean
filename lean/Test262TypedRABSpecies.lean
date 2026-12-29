import Test262TypedRABSpeciesCross
import Test262TypedRABSpeciesRun
import Test262IteratorFragments

/-!
Per-constructor loops are separate from the final cross-width
assertions, which are executed exactly once in either byte order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IteratorFragments (Spells Chunk)

def Piece.valid : Piece → Bool
  | .loop p => p.valid
  | .half p => p.valid

def Ran : Piece → Prop
  | .loop p => ∀ le enabled,
    TypedArrayFamily.Visits (Run p le) (ForOf.Resize.constructors enabled)
  | .half p => ∀ le, ∃ h t, Partial p le h t

def verify (p : Program) := !p.cases.isEmpty && p.cases.all Piece.valid
def Passed (p : Program) := p.cases ≠ [] ∧ ∀ c ∈ p.cases, Ran c

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.not_eq_true',Values.checked_all] at ok
  refine ⟨fun empty => ?_,fun c member => ?_⟩
  · rw [empty] at ok;cases ok.1
  · have done := ok.2 c member
    cases c with
    | half x => exact partialCase done
    | loop x =>
      exact fun le _ => TypedArrayFamily.visits_iff.mpr (fun e _ => executed done le e)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩

namespace Staged

structure Certificate (s : String) where
  tree : Chunk read true s
  program : Program
  parsed : grouped tree.items = some program
  tested : verify program = true

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ Spells read true items source ∧
    grouped items = some p ∧ Passed p

theorem passBoth {src pre source : String} (cert : Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  ⟨pre,source,_,_,congrArg (script strict) bind,comment,cert.tree.source,cert.parsed,
    sound cert.tested⟩
end Staged
end JsProof.Test262.TypedRABSpecies

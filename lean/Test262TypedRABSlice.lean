import Test262TypedRABSliceRun
import Test262IteratorFragments

/-!
Each full for-of statement is a separate fragment. A balanced tree of
literal equalities records all bytes in their original order. Every case
is proven for both byte orders and both supported Float16 rosters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSlice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IteratorFragments (Spells Chunk)

def verify (p : Program) := !p.cases.isEmpty && p.cases.all Piece.verify

def Passed (p : Program) :=
  p.cases ≠ [] ∧ ∀ c ∈ p.cases, ∀ le enabled,
    TypedArrayFamily.Visits (Ran c le) (ForOf.Resize.constructors enabled)

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.not_eq_true',Values.checked_all] at ok
  refine ⟨fun empty => ?_,fun c member le enabled => TypedArrayFamily.visits_iff.mpr ?_⟩
  · rw [empty] at ok;cases ok.1
  · intro e _
    exact called (ok.2 c member) le e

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
end JsProof.Test262.TypedRABSlice

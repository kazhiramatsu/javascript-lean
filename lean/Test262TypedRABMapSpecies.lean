import Test262TypedRABMapSpeciesEffects
import Test262IteratorFragments

/-!
Raw source binding and the complete constructor roster for the
shared callback and each independent loop. Both strictness choices
yield the same local and class binding semantics here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABMapSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IteratorFragments (Spells Chunk)

def verify (p : Program) := !p.loops.isEmpty && p.loops.all Scenario.check
def Passed (p : Program) := p.loops ≠ [] ∧
  ∀ r ∈ p.loops, ∀ le enabled,
    TypedArrayFamily.Visits (Run r le) (ForOf.Resize.constructors enabled)

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.not_eq_true',Values.checked_all] at ok
  refine ⟨fun empty => ?_,fun _ mem le _ =>
    TypedArrayFamily.visits_iff.mpr (fun e _ => execute (ok.2 _ mem) le e)⟩
  rw [empty] at ok
  cases ok.1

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
end JsProof.Test262.TypedRABMapSpecies

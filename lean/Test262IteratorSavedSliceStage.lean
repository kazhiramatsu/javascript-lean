import Test262IteratorSavedSlice

/-!
Bind every command to the full input through the shared fragment
certificate. Split the two numeric projections to bound replay costs.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorSavedSlice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open IteratorSearch (Edit argument start update)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open IteratorRegrow (Views)
open IteratorResizeSlice (Input Equal compareValues)
open IteratorStable (Action Part)


namespace Staged
open IteratorFragments (Spells Chunk)
open IteratorStable (check empty assemble)

def step (vs : Views) (s : Buffer) (a : Action Query) := a.allowed (test vs) s

theorem observe (vs : Views) (s : Buffer) (q : Query)
    (num : q.accept vs s false = true) (big : q.accept vs s true = true) :
    step vs s (.observe q) = true :=
  Bool.and_eq_true_iff.mpr ⟨num,big⟩

theorem stop (vs : Views) (s : Buffer) : check (test vs) s [] = true := rfl

theorem more (vs : Views) (s t : Buffer) (a : Action Query) (rest : List (Action Query))
    (valid : step vs s a = true) (next : a.next s = t)
    (tail : check (test vs) t rest = true) :
    check (test vs) s (a::rest) = true := by
  rw [check,next]
  exact Bool.and_eq_true_iff.mpr ⟨valid,tail⟩

theorem checked (p : Script) (init : ready p = true)
    (commands : check (test p.setup.views) (empty p.setup.initial) p.actions = true) :
    verify p = true := Bool.and_eq_true_iff.mpr ⟨init,commands⟩

def grouped (parts : List Piece) : Option Script := assemble parts

structure Certificate (s : String) where
  tree : Chunk read true s
  program : Script
  parse : grouped tree.items = some program
  executed : verify program = true

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ Spells read true items source ∧
    grouped items = some p ∧ Passed p

theorem passBoth {src pre source : String} (cert : Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  ⟨pre,source,_,_,congrArg (script strict) bind,comment,cert.tree.source,cert.parse,sound cert.executed⟩

end Staged
end JsProof.Test262.IteratorSavedSlice

import Test262TypedRABViews

/-!
One proof per complete syntactic unit, then one per action against
the exact buffer carried from the preceding action.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABViews
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (Bytes zeros)
open Resizable (Block)
open IteratorResize (Buffer Image Region Name owner extent Trace iterator layout HeapState)
open IteratorRegrow (Views)
open IteratorStable (Setup Action Engine Grammar Part)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site name throwing)
open TypedRABIterator.Read (direct)
open IteratorRegrow.Read (fromTokens)
namespace Staged
open IteratorFragments (Spells Chunk)

def ready (p : Script) := p.body.setup.valid

def operation (p : Script) := test p.kind p.body.setup.views

def step (p : Script) (s : Buffer) (a : Action Query) : Bool :=
  a.allowed (operation p) s

theorem stop (p : Script) (s : Buffer) :
    IteratorStable.check (operation p) s [] = true := rfl

theorem more (p : Script) (s t : Buffer) (a : Action Query) (rest : List (Action Query))
    (valid : step p s a = true) (next : a.next s = t)
    (tail : IteratorStable.check (operation p) t rest = true) :
    IteratorStable.check (operation p) s (a::rest) = true := by
  rw [IteratorStable.check,next]
  exact Bool.and_eq_true_iff.mpr ⟨valid,tail⟩

theorem checked (p : Script) (init : ready p = true)
    (commands : IteratorStable.check (operation p) (IteratorStable.empty p.body.setup.initial)
      p.body.actions = true) : p.both = true :=
  Bool.and_eq_true_iff.mpr ⟨init,commands⟩

structure Certificate (s : String) where
  tree : Chunk read true s
  program : Script
  parse : grouped tree.items = some program
  executed : program.both = true

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ Spells read true items source ∧
    grouped items = some p ∧ Passed p

theorem passBoth {src pre source : String} (cert : Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  ⟨pre,source,_,_,congrArg (script strict) bind,comment,cert.tree.source,cert.parse,
    sound cert.executed⟩
end Staged
end JsProof.Test262.TypedRABViews

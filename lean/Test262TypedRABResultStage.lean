import Test262TypedRABResult

/-!
A separate certificate for each number family and every mutation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABResult
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (atIndex concrete projected callbackId)
open ArrayCallback (Method Invocation Trail)
open TypedArrays.Callback (Plan Traversal)
open IteratorStable (Context Engine Module Action Part Grammar Handler)
open KeyedTable.Read (take text word datum Reader)
open IteratorResize.Read (nat width site name throwing)
open TypedRABCallback (State Memory initial project sink value validated Creates creates Stored)
open TypedSpeciesDefault (fresh)
open TypedArrayIndex (Filled exactCell)
namespace Staged
open IteratorFragments (Spells Chunk)

def ready (p : Script) := p.setup.valid

def operation (p : Script) := test p.declarations p.setup.views

def step (p : Script) (s : Buffer) (a : Action Query) : Bool :=
  a.allowed (operation p) s

def binding (p : Script) (q : Query) := decide (p.declarations = [q.op])

theorem observe (p : Script) (s : Buffer) (q : Query)
    (name : binding p q = true)
    (num : run p.setup.views s false q = true) (big : run p.setup.views s true q = true) :
    step p s (.observe q) = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨name,num⟩,big⟩

theorem stop (p : Script) (s : Buffer) :
    IteratorStable.check (operation p) s [] = true := rfl

theorem more (p : Script) (s t : Buffer) (a : Action Query) (rest : List (Action Query))
    (valid : step p s a = true) (next : a.next s = t)
    (tail : IteratorStable.check (operation p) t rest = true) :
    IteratorStable.check (operation p) s (a::rest) = true := by
  rw [IteratorStable.check,next]
  exact Bool.and_eq_true_iff.mpr ⟨valid,tail⟩

theorem checked (p : Script) (init : ready p = true)
    (commands : IteratorStable.check (operation p) (IteratorStable.empty p.setup.initial)
      p.actions = true) : verify p = true :=
  Bool.and_eq_true_iff.mpr ⟨init,commands⟩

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
  ⟨pre,source,_,_,congrArg (script strict) bind,comment,cert.tree.source,cert.parse,
    sound cert.executed⟩
end Staged
end JsProof.Test262.TypedRABResult

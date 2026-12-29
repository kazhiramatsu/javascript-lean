import Test262TypedRABLocate

/-!
Separate lexical binding and execution certificates for long scripts.
Mutations persist through both numeric and BigInt observations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABLocate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory initial emitted atIndex concrete projected)
open IteratorStable (Setup Action Engine)
open IteratorLocate (Raw Call Line)
open ArraySearch (Method)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site name)

namespace Staged
open IteratorFragments (Spells Chunk)

def ready (p : Script) := p.setup.valid

def step (vs : Views) (s : Buffer) (a : Action Query) : Bool :=
  a.allowed (test vs) s

theorem observe (vs : Views) (s : Buffer) (q : Query)
    (num : run vs s false q = true) (big : run vs s true q = true) :
    step vs s (.observe q) = true := Bool.and_eq_true_iff.mpr ⟨num,big⟩

theorem stop (vs : Views) (s : Buffer) :
    IteratorStable.check (test vs) s [] = true := rfl

theorem more (vs : Views) (s t : Buffer) (a : Action Query) (rest : List (Action Query))
    (valid : step vs s a = true) (next : a.next s = t)
    (tail : IteratorStable.check (test vs) t rest = true) :
    IteratorStable.check (test vs) s (a::rest) = true := by
  rw [IteratorStable.check,next]
  exact Bool.and_eq_true_iff.mpr ⟨valid,tail⟩

theorem checked (p : Script) (init : ready p = true)
    (commands : IteratorStable.check (test p.setup.views) (IteratorStable.empty p.setup.initial)
      p.actions = true) : p.both = true :=
  Bool.and_eq_true_iff.mpr ⟨init,commands⟩

structure Certificate (s : String) where
  tree : Chunk read true s
  program : Script
  parse : grouped tree.items = some program
  executed : program.both = true

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ Spells read true items source ∧
    grouped items = some p ∧ Passed items p

theorem passBoth {src pre source : String} (cert : Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  ⟨pre,source,_,_,congrArg (script strict) bind,comment,cert.tree.source,cert.parse,
    sound cert.parse cert.executed⟩

end Staged
end JsProof.Test262.TypedRABLocate

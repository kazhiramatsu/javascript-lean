import Test262TypedRABWindow

/-!
Split source binding at complete commands. Each accepted syntactic piece
must verify independently and the complete lexical layout must assemble.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABWindow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open TypedArrays.Window (Method Span)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (atIndex concrete projected normalize emitted cells)
open IteratorStable (Module Action Part Grammar)
open KeyedTable.Read (take text word datum Reader number)
open IteratorResize.Read (nat name throwing)
open TypedSpeciesDefault (fresh)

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
end JsProof.Test262.TypedRABWindow

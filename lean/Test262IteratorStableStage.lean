import Test262IteratorStable

/-!
The fragment certificate binds each lexical piece to a literal and
the concatenation to the full body. Each command gets a proof for the
current state, so buffer mutations never require rechecking earlier
assertions inside a later reduction.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Fixed SetRead)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar conversion load observed)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image Site owner extent span)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory Plan initial operations emitted)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat site name)
open Assign (lengthKey indexKey)


namespace Staged
open IteratorFragments (Spells Chunk)

def ready (p : Script) := distinct p.declarations && p.setup.valid

def step (c : Context) (s : Buffer) (a : Action Query) : Bool :=
  a.allowed (test c) s

theorem observe (c : Context) (s : Buffer) (q : Query)
    (binding : q.scoped c = true) (num : q.accept c s false = true)
    (big : q.accept c s true = true) : step c s (.observe q) = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨binding,num⟩,big⟩

theorem stop (c : Context) (s : Buffer) :
    check (test c) s [] = true := rfl

theorem more (c : Context) (s t : Buffer) (a : Action Query) (rest : List (Action Query))
    (valid : step c s a = true) (next : a.next s = t)
    (tail : check (test c) t rest = true) :
    check (test c) s (a::rest) = true := by
  rw [check,next]
  exact Bool.and_eq_true_iff.mpr ⟨valid,tail⟩

theorem checked (mode : Bool) (p : Script)
    (init : ready p = true)
    (commands : check (test (context mode p)) (empty p.setup.initial) p.actions = true) :
    verify mode p = true := by
  obtain ⟨ds,setup⟩ := Bool.and_eq_true_iff.mp init
  exact Bool.and_eq_true_iff.mpr ⟨ds,Bool.and_eq_true_iff.mpr ⟨setup,commands⟩⟩

def grouped (parts : List Piece) : Option Script := assemble parts

structure Certificate (mode : Bool) (s : String) where
  tree : Chunk read true s
  program : Script
  parse : grouped tree.items = some program
  executed : verify mode program = true

def Pass (mode strict : Bool) (effective : String) : Prop :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ Spells read true items source ∧
    grouped items = some p ∧ Passed mode p

theorem passBoth {mode : Bool} {src pre source : String} (cert : Certificate mode source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass mode strict (script strict src) :=
  ⟨pre,source,_,_,congrArg (script strict) bind,comment,cert.tree.source,cert.parse,sound cert.executed⟩

end Staged
end JsProof.Test262.IteratorStable

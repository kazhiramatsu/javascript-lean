import Test262TypedRABStableRun
import Test262TypedRABStableRead

/-!
Bind the complete body to individually validated lexical fragments.
Each mutation supplies the actual buffer for the next observation. The
receiver validation is proved before every direct TypedArray operation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory initial emitted atIndex callbackId)
open ArrayCallback (Method Invocation Trail)
open TypedArrays.Callback (Plan Traversal)
open IteratorStable (Context Engine Module Action Part Grammar Expected Handler)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site name)
open IteratorStable (distinct check empty assemble)

def Pass (a strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed a p

theorem passBoth {a : Bool} {p : Script} {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify a p = true) (mode : Bool) : Pass a mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,sound checked⟩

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
end JsProof.Test262.TypedRABStable

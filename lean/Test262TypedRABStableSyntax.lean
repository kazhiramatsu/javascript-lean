import Test262IteratorStableStage
import Test262TypedRABCallbackTarget

/-!
Direct use of the typed receiver. Borrowed Array.prototype methods use
a different entry operation. Here an out-of-bounds receiver must fail
before the first predicate or reducer call.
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

abbrev Tokens := IteratorStable.Tokens
abbrev Parts := List KeyedTable.Read.Atom

structure Query where
  call : IteratorStable.Query
  raises : Bool
  deriving Repr, Lean.ToExpr

abbrev Piece := Part Handler Query
abbrev Script := Module Handler Query

def supported : Method → Bool
  | .map | .filter => false
  | _ => true

def Query.scoped (q : Query) (ctx : Context) :=
  q.call.scoped ctx && supported q.call.method

theorem established {q : Query} {ctx : Context} (ok : q.scoped ctx = true) :
    q.call.isArray = ctx.array ∧ q.call.fn ∈ ctx.functions ∧ supported q.call.method = true := by
  rw [Query.scoped,Bool.and_eq_true,IteratorStable.Query.scoped,Bool.and_eq_true,
    decide_eq_true_eq,IteratorStable.bound_iff] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

def Query.view (q : Query) (v : Views) := v.get q.call.view
def Query.number (q : Query) (v : Views) (s : Buffer) :=
  (q.view v).length s.size

def Query.plan (q : Query) (v : Views) (s : Buffer) (big : Bool) (len : Nat) : Plan State :=
  let get := fun (_ : Memory) i => atIndex big (q.view v) s i
  ⟨⟨get,q.call.invoke,fun _ _ _ => none⟩,q.call.method,owner,callbackId,
    q.call.request.extra,len,0⟩

def Query.accept (ctx : Context) (s : Buffer) (big : Bool) (q : Query) : Bool :=
  match q.number ctx.views s with
  | none => q.raises
  | some n => !q.raises && ((q.plan ctx.views s big n).run initial).any q.call.post

def test (ctx : Context) (s : Buffer) (q : Query) :=
  q.scoped ctx && q.accept ctx s false && q.accept ctx s true
end JsProof.Test262.TypedRABStable

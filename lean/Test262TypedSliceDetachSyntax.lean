import ObjectTypedWindowRefresh
import Test262TypedSpeciesDefaultCreate
import Test262TypedWindowCast
import Test262TypedSpan

/-!
Three slice requests and their species effects. Each request carries the
source length, the actual index arguments and the counter at method entry.
In the two-call case the second invocation sees the first counter update.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrays.Window (Span Transfer)
open TypedArrays.Species (Arguments Sufficient Produced)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built Detached)
open TypedSpecies (Memory sourceBuffer outputBuffer resultId initial customId)
open SpeciesConstructor (Selected)

inductive Hook where
  | getter
  | same
  | other (pivot alt : Element)
  | result
  deriving Repr, Lean.ToExpr, DecidableEq

def Hook.kind (e : Element) : Hook → Element
  | .other pivot alt => if e = pivot then alt else pivot
  | _ => e

def Hook.target (h : Hook) (count : Nat) : Request :=
  match h with
  | .same => .via count
  | _ => .direct count

def Hook.constructor : Hook → Nat
  | .getter => 2
  | _ => customId

def Hook.owner : Hook → Nat
  | .result => outputBuffer
  | _ => sourceBuffer

inductive Scenario where
  | positive | empty | cancel
  deriving Repr, Lean.ToExpr, DecidableEq

def Scenario.size : Scenario → Nat
  | .positive => 1
  | .empty => 0
  | .cancel => 4

def Scenario.request : Scenario → TypedArrays.Window.Request
  | .cancel => ⟨.slice,num 1,num 1⟩
  | _ => ⟨.slice,.undef,.undef⟩

def Scenario.span : Scenario → Span
  | .positive => ⟨0,1,false⟩
  | .empty => ⟨0,0,false⟩
  | .cancel => ⟨1,1,false⟩

def Scenario.before : Scenario → Nat
  | .empty => 0
  | _ => 1

def Scenario.source (s : Scenario) : Request := .via s.size

structure Task where
  run : Scenario
  hook : Hook
  deriving Repr, Lean.ToExpr

def Task.target (a : Task) := a.hook.target a.run.span.count

structure Program where
  family : Family
  hook : Hook
  /-- none means the positive-count TypeError assertion. Otherwise the two
  zero-count calls, the first counter assertion and the optional observations
  of the second result are retained. -/
  pair : Option (Nat × Bool)
  finalCount : Nat
  deriving Repr, Lean.ToExpr
end JsProof.Test262.TypedSliceDetach

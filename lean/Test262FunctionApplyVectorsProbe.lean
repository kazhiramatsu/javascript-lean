import Test262FunctionApplyVectorsMapped

/-! Install an inherited writable value before the first getter. Each own getter verifies its receiver and appends its marker before returning. No getter is installed at the inherited position. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionApplyVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)

open FunctionThis (Family)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)
open FunctionCallVectors (same)
open FunctionDispatch.Effects (applyWith returned_iff Failed failed_iff)

structure Slot where
  mark : Text
  value : Nat
  deriving Repr, Lean.ToExpr

structure Plan where
  left : Slot
  mid : Slot
  right : Slot
  number : Nat
  deriving Repr, Lean.ToExpr

def accessor (i : Nat) := Descriptor.accessor (some i) none true true

def getters := initial {node with properties :=
  [(lengthKey,.fresh (num 4)),(indexKey 0,accessor 11),(indexKey 1,accessor 12),
    (indexKey 3,accessor 13)]}

def install (p : Plan) : Option World := do
  let (.normal true,h) ← Objects.set inert getters 0 (indexKey 2) (num p.number) (.object 0) 1 | none
  return h

theorem installed {p h} (ok : install p = some h) :
    Objects.Set inert getters 0 (indexKey 2) (num p.number) (.object 0) 1 (.normal true,h) := by
  unfold install at ok
  apply set_iff.mpr
  cases ok
  rfl

def note (slot : Slot) (h : World) : Outcome State V :=
  match append h (.primitive (.text slot.mark)) with
  | some t => (.normal (num slot.value),t)
  | none => (.typeError,h)

def getSlot (p : Plan) : Calls State
  | 11,.object 4,[],h => note p.left h
  | 12,.object 4,[],h => note p.mid h
  | 13,.object 4,[],h => note p.right h
  | _,_,_,h => (.typeError,h)

def pi : V := .primitive (.number (.ofBits 0x400921fb54442d18))
def nan : V := .primitive (.number .nan)

def capture (h : World) (v : V) :=
  {h with extra := {h.extra with seen := v, calls := h.extra.calls + 1}}

def body (strict : Bool) (last : V) : FunctionDispatch.Invoke State := fun h _ arg vs => do
  let (v,s) ← ArrayCallback.bindThis (fun _ _ => none) 0 strict h arg
  let t ← append (capture s v) last
  mapCall strict t vs

end JsProof.Test262.FunctionApplyVectors

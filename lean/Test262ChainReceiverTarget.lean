import Test262ChainReceiverCall
import Test262FunctionNewRealm

/-!
Bare invocation of the function value in new.target?.() and a separate ordinary IIFE. Strictness controls the ordinary this substitution for both. The fresh constructor result is a distinct value obtained from the newTarget prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainReceiver
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ObjectBox (World State Brand put)
open ChainFlow (Ops run Runs run_iff data call_receiver)
open AssignmentProperty (Layout)

namespace Target
open FunctionNew (ordinary)
open FunctionNew.Base (construct Constructed fresh)
open AsyncActivation (bindThis)

/-- These calls are on ordinary function values. No environment or
property reference supplies a this value to either expression. -/
def direct (global : ObjectId) (strict : Bool) := bindThis global strict .absent

def iife (global fn : ObjectId) (strict : Bool) : Handler := fun h f receiver => do
  guard (f = .object fn ∧ receiver = .undef)
  pure (.normal (direct global strict),h)

def ordinaryCall (global fn : ObjectId) (strict : Bool) (h : World) :=
  run (ops (iife global fn strict)) h (.value (.object fn)) [.next false (.apply ())]

def capture (global fn : ObjectId) (strict written : Bool) : Handler := fun h f receiver => do
  guard (f = .object fn ∧ receiver = .undef)
  pure (.normal .undef,save h written (direct global strict))

def expression (global fn : ObjectId) (strict written : Bool) (newTarget : V) (h : World) :=
  run (ops (capture global fn strict written)) h (.value newTarget) [.next true (.apply ())]

theorem without_new (global fn : ObjectId) (strict written : Bool) (h : World) :
    expression global fn strict written .undef h = some (.normal .undef,h) := rfl

theorem same_this (global invokeFn base : ObjectId) (strict written : Bool) (h u : World) :
    ordinaryCall global invokeFn strict h = some (.normal (direct global strict),h) ∧
    expression global base strict written (.object base) u =
      some (.normal .undef,save u written (direct global strict)) := by
  have invoke : iife global invokeFn strict h (.object invokeFn) .undef =
      some (.normal (direct global strict),h) := by
    rw [iife,permit ⟨rfl,rfl⟩]
    rfl
  have call : capture global base strict written u (.object base) .undef =
      some (.normal .undef,save u written (direct global strict)) := by
    rw [capture,permit ⟨rfl,rfl⟩]
    rfl
  constructor
  · change chain (chain (iife global invokeFn strict h (.object invokeFn) .undef) _) _ = _
    rw [invoke]
    rfl
  · change chain (chain (capture global base strict written u (.object base) .undef) _) _ = _
    rw [call]
    rfl

theorem mode_difference (global : ObjectId) :
    direct global false = .object global ∧ direct global true = .undef ∧
    direct global false ≠ direct global true := ⟨rfl,rfl,by intro bad; cases bad⟩

structure Frame where
  global : ObjectId
  base : ObjectId
  foo : ObjectId
  observeThis : ObjectId
  list : ObjectId

/-- The ordinary body of Foo consumes the constructor environment's
newTarget. Its fresh receiver is deliberately unused by the source. -/
def body (r : Frame) (strict written : Bool) : FunctionNew.Base.Body State := fun _ h =>
  expression r.global r.base strict written (.object r.base) h

def calls : Objects.Calls State := fun _ _ _ h => (.typeError,h)

def build (r : Frame) (strict written : Bool) (h : World) :=
  construct calls (body r strict written) 0 r.base h.nodes.length h

theorem from_newTarget {h t : World} {r : Frame} {proto : V}
    (read : Objects.Get calls h r.base (key "prototype") (.object r.base)
      h.nodes.length (.normal proto,t)) (strict written : Bool) :
    let (i,u) := t.allocate (fresh 0 proto)
    build r strict written h =
      some (.normal (.object i),save u written (direct r.global strict)) ∧
    t.node i = none ∧
    (save u written (direct r.global strict)).node i = some (fresh 0 proto) := by
  obtain ⟨absent,installed,_⟩ := FunctionNew.Base.entered_at
    (fallback := 0) (proto := proto) (t := t) rfl
  refine ⟨FunctionNew.Base.construct_iff.mpr ?_,absent,installed⟩
  exact FunctionNew.Base.returned_primitive read rfl
    (same_this r.global r.observeThis r.base strict written h _).2

end Target

end JsProof.Test262.ChainReceiver

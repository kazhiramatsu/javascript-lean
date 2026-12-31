import Test262ArgumentIteratorFramesLayout

/-! An alias must resolve to the current realm's values object, not only to another function with the same name. The symbolic flag affects mapping, never the original descriptor attributes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIteratorFrames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open Iteration
open ArgumentIsolation (project nat)

def observation (m : Frame) :=
  (m.heap.node m.id).bind fun o => o.own symbol

def calleeOf (m : Frame) :=
  (m.heap.node m.id).bind fun o => o.own ArgumentScripts.calleeKey

def target (m : Frame) := Indexed.read (project m) m.id symbol

def methodName (m : Frame) : Option V := do
  let .object j ← target m | none
  Indexed.read (project m) j (key "name")

def seeded (q : Actuals) :=
  (init q).getD ⟨DescriptorScripts.fresh,0,[]⟩

theorem prepared (q : Actuals) : init q = some (seeded q) := by
  cases q with
  | mk b _ _ _ => cases b <;> rfl'

theorem descriptor (q : Actuals) :
    let m := seeded q
    identity m = some (m.id+2) ∧
    observation m = some (.data (.object (m.id+2)) true false true) ∧
    calleeOf m = some (ArgumentScripts.calleeDescriptor q.unpack (m.id+1)) ∧
    target m = some (.object (m.id+2)) ∧ methodName m = some (FunctionSurface.str "values") := by
  cases q with
  | mk b _ _ _ =>
    cases b <;> refine ⟨?_,?_,?_,?_,?_⟩ <;> rfl'

theorem retains (a b c : Nat) :
    let m := seeded ⟨true,a,b,c⟩
    DescriptorScripts.lookup m.heap "a" = some (num a) ∧
    Indexed.read (project m) m.id (Assign.indexKey 0) = some (.object 1) ∧
    Indexed.read (project m) 1 (Assign.indexKey 0) = some (num a) := by
  refine ⟨?_,?_,?_⟩ <;> rfl'

end JsProof.Test262.ArgumentIteratorFrames

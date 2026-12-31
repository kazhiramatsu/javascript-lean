import Test262ArgumentIteratorFramesSnapshot

/-! A successful method dispatch checks the object identity in the current realm. Reading the name on an unsupported non-callable target cannot stand in for this check. -/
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

def original (m : Frame) : Option Bool := do
  let j ← identity m
  return decide (target m = some (.object j))

def Original (m : Frame) :=
  ∃ j, identity m = some j ∧
    ∀ call, Get call (project m) m.id symbol (.object m.id) (project m).nodes.length
      (.normal (.object j),project m)

theorem original_method {m} (ok : original m = some true) : Original m := by
  unfold original at ok
  obtain ⟨j,hit,r⟩ := unpack ok
  exact ⟨j,hit,Indexed.get_data (of_decide_eq_true (Option.some.inj r))⟩

def title (m : Frame) (s : Text) := decide (methodName m = some (.primitive (.text s)))

theorem title_at {m s} (ok : title m s = true) :
    ∃ j, target m = some (.object j) ∧
      ∀ call, Get call (project m) j (key "name") (.object j) (project m).nodes.length
        (.normal (.primitive (.text s)),project m) := by
  have read : methodName m = some (.primitive (.text s)) := of_decide_eq_true ok
  unfold methodName at read
  obtain ⟨v,obj,field⟩ := unpack read
  cases v with
  | object i => exact ⟨i,obj,Indexed.get_data field⟩
  | _ => cases field

def contains (m : Frame) (wanted : Bool) :=
  decide (FunctionSurface.has (project m) m.id symbol = some wanted)

theorem membership {m wanted} (ok : contains m wanted = true) :
    ∃ hit, Search (project m) m.id symbol 4 hit ∧ hit.isSome = wanted :=
  FunctionSurface.has_search (of_decide_eq_true ok)

end JsProof.Test262.ArgumentIteratorFrames

import Test262ArgumentIteratorFramesCursor

/-! Repeated next calls use the current world and preserve the terminal cursor. The spread path drains the same iterator to exhaustion. -/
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

def stepList (q : Actuals) : World → List Result → Option World
  | w,[] => some w
  | w,r::rs => do stepList q (← step q w r) rs

inductive Advanced (q : Actuals) : World → List Result → World → Prop
  | done {w} : Advanced q w [] w
  | next {w r t rs u} : Stepped q w r t → Advanced q t rs u → Advanced q w (r::rs) u

theorem advanced {q w rs u} (ok : stepList q w rs = some u) : Advanced q w rs u := by
  induction rs generalizing w with
  | nil => cases ok;exact .done
  | cons _ _ ih =>
    rw [stepList] at ok
    obtain ⟨_,h,k⟩ := unpack ok
    exact .next (stepped h) (ih k)

def collect (m : Frame) : Option (List V × Store) := do
  let w ← beginValues m
  let (vs,t) ← Indexed.collect ops 12 w
  return (vs,t.heap)

def Drained (m : Frame) (vs : List V) (h : Store) :=
  Original m ∧ ∃ t, Indexed.Collected ops (begin (project m) m.id) vs t ∧ t.heap = h

theorem drained {m vs h} (ok : collect m = some (vs,h)) : Drained m vs h := by
  unfold collect at ok
  obtain ⟨w,a,r⟩ := unpack ok
  obtain ⟨original,rfl⟩ := began a
  obtain ⟨⟨_,t⟩,b,r⟩ := unpack r
  cases r
  exact ⟨original,t,(Indexed.collected b).1,rfl⟩

end JsProof.Test262.ArgumentIteratorFrames

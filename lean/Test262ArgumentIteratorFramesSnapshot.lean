import Test262ArgumentIteratorFramesMutation
import Test262FunctionStorage

/-! Capture the current symbol descriptor as a fresh ordinary object. Compare value against the local realm's values function and read all three attributes, without invoking the iterator. -/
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

structure ExpectedFlags where
  value : Bool
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Lean.ToExpr

def matchesField (s : Store) (j : ObjectId) (k : String) (v : V) : Bool :=
  decide (FunctionSurface.read s j (key k) = some v)

def flags (m : Frame) (f : ExpectedFlags) : Option Bool := do
  let i ← identity m
  let (j,s) ← FunctionStorage.capture (project m) m.id symbol
  return decide (FunctionSurface.has s j (key "value") = some f.value) &&
    (matchesField s j "value" (.object i) &&
     (matchesField s j "writable" (flag f.writable) &&
      (matchesField s j "enumerable" (flag f.enumerable) &&
       matchesField s j "configurable" (flag f.configurable))))

def FieldAt (s : Store) (j : ObjectId) (k : String) (v : V) :=
  Get FunctionSurface.call s j (key k) (.object j) 4 (.normal v,s)

theorem field_at {s j k v} (ok : matchesField s j k v = true) :
    FieldAt s j k v := FunctionSurface.read_get (of_decide_eq_true ok)

def Inspected (m : Frame) (f : ExpectedFlags) :=
  ∃ i j s hit, identity m = some i ∧ FunctionStorage.Captured (project m) m.id symbol j s ∧
    Search s j (key "value") 4 hit ∧ hit.isSome = f.value ∧
    FieldAt s j "value" (.object i) ∧ FieldAt s j "writable" (flag f.writable) ∧
    FieldAt s j "enumerable" (flag f.enumerable) ∧
    FieldAt s j "configurable" (flag f.configurable)

theorem inspected {m f} (ok : flags m f = some true) : Inspected m f := by
  unfold flags at ok
  obtain ⟨i,h,r⟩ := unpack ok
  obtain ⟨⟨j,s⟩,cap,r⟩ := unpack r
  obtain ⟨a,r⟩ := Bool.and_eq_true_iff.mp (Option.some.inj r)
  obtain ⟨b,r⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨c,r⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨hit,read,flagged⟩ := FunctionSurface.has_search (of_decide_eq_true a)
  exact ⟨i,j,s,hit,h,FunctionStorage.captured cap,read,flagged,
    field_at b,field_at c,field_at d,field_at e⟩

end JsProof.Test262.ArgumentIteratorFrames

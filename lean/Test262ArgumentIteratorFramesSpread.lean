import Test262ArgumentIteratorFramesYield

/-! Ordinary spread and spread through the installed generator use their respective exhaustion rules. Each resulting dense array is compared recursively. -/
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

def range (m : Frame) : Option (List Nat) → Option (List V × Store)
  | none => collect m
  | some xs => do
    let t ← replace m
    let vs ← runGenerator xs
    return (vs,project t)

def Range (m : Frame) : Option (List Nat) → List V → Store → Prop
  | none,vs,h => Drained m vs h
  | some xs,vs,h => ∃ t, Replaced m t ∧ Exhausted xs vs ∧ h = project t

theorem ranged {m xs vs h} (ok : range m xs = some (vs,h)) : Range m xs vs h := by
  cases xs with
  | none => exact drained ok
  | some ns =>
    rw [range] at ok
    obtain ⟨t,a,r⟩ := unpack ok
    obtain ⟨_,b,r⟩ := unpack r
    cases r
    exact ⟨t,replaced a,exhausted b,rfl⟩

def spread (q : Actuals) (m : Frame) (gen : Option (List Nat)) (xs : List Item) : Option Bool := do
  let (vs,h) ← range m gen
  let es ← projectMany q h vs
  return deep (.array es) (.array (xs.map Item.expr))

def Spread (q : Actuals) (m : Frame) (gen : Option (List Nat)) (xs : List Item) :=
  ∃ vs h es, Range m gen vs h ∧ Projected q h vs es ∧ Deep (.array es) (.array (xs.map Item.expr))

theorem spread_checked {q m gen xs} (ok : spread q m gen xs = some true) : Spread q m gen xs := by
  unfold spread at ok
  obtain ⟨⟨_,_⟩,a,r⟩ := unpack ok
  obtain ⟨_,b,r⟩ := unpack r
  exact ⟨_,_,_,ranged a,projected_all b,deep_checked (Option.some.inj r)⟩

end JsProof.Test262.ArgumentIteratorFrames

import Test262FunctionBuiltinLengthEdits
import ObjectIteratorIndexedDrain

/-! Ordinary array traversal, with every body heap threaded through the next IteratorStepValue, including the final exhausted step. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBuiltinLength
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)

open Iteration
open IteratorResult (valueKey doneKey)

structure Program where
  targets : List Target
  expectations : Assertions
  deriving Lean.ToExpr

def refs (xs : List Target) := xs.map fun t => Objects.Value.object t.atId
def arrayOf (xs : List Target) :=
  Arrays.build (some 3) xs.length ((refs xs).map some)
def ops : Indexed.Ops Unit := Indexed.plain ⟨0,3⟩
abbrev W := Indexed.World Unit

def start (xs : List Target) :=
  Indexed.start (initial.allocate (arrayOf xs)).2 initial.nodes.length .value

def walk (a : Assertions) : List Target → W → Option W
  | [],w => do
    let (j,u) ← Indexed.next ops w
    guard (Indexed.read u.heap j doneKey == some (flag true))
    return u
  | x::xs,w => do
    let (j,u) ← Indexed.next ops w
    guard (Indexed.read u.heap j doneKey == some (flag false) &&
      Indexed.read u.heap j valueKey == some (.object x.atId))
    let m ← runBody a u.heap x.atId
    walk a xs {u with heap:=m}

inductive Loop (a : Assertions) : List Target → W → W → Prop where
  | stop (step : Indexed.Step ops w (j,t))
      (done : Indexed.read t.heap j doneKey = some (flag true)) :
      Loop a [] w t
  | next {x : Target} (element : Projected x) (step : Indexed.Step ops w (j,u))
      (live : Indexed.read u.heap j doneKey = some (flag false))
      (value : Indexed.read u.heap j valueKey = some (.object x.atId))
      (effect : Body a u.heap x.atId m)
      (rest : Loop a xs {u with heap:=m} t) : Loop a (x::xs) w t

theorem looped {a xs w t} (ok : walk a xs w = some t) : Loop a xs w t := by
  induction xs generalizing w with
  | nil =>
    unfold walk at ok
    obtain ⟨⟨j,u⟩,step,r⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,flag,r⟩ := Assign.bind_some_iff.mp r
    cases r
    exact .stop (Indexed.step_iff.mp step) (eq_of_beq (guarded flag))
  | cons x xs ih =>
    unfold walk at ok
    obtain ⟨⟨j,u⟩,step,r⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,flags,r⟩ := Assign.bind_some_iff.mp r
    obtain ⟨live,value⟩ := Bool.and_eq_true_iff.mp (guarded flags)
    obtain ⟨m,run,r⟩ := Assign.bind_some_iff.mp r
    exact .next (projected x) (Indexed.step_iff.mp step) (eq_of_beq live)
      (eq_of_beq value) (body run) (ih r)

end JsProof.Test262.FunctionBuiltinLength

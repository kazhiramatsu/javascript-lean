import Test262IteratorAttemptVerify

/-!
Read the method through the global, constructor and prototype data
properties. This intrinsic slice supplies the typeof operand. The
receiver heap for the two array calls is separate as no reference to
any of these intrinsic objects is stored in the sample or its results.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAttempt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar load)
open TypedArrayResize (format)
open IteratorResize (Buffer Region owner)
open ArrayCallback (Method Invocation Trail)
open IteratorResizeCallback (State Memory Plan callbackId initial operations)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat)
open Assign (lengthKey indexKey)

open GeneratorMeta (ascii World fn)
open IteratorPlan (staticRead static_get)

def world : World :=
  let global : Object := {prototype:=some 0,properties:=[
    (key "ArrayBuffer",.data (.object 3) true false true)]}
  let ctor := fn 1 "ArrayBuffer" 1 [(key "prototype",.data (.object 4) false false false)]
  let proto : Object := {prototype:=some 0,properties:=[
    (key "resize",.data (.object 5) true false true)]}
  {helpers:=.plain,heap:=⟨[{},{prototype:=some 0},global,ctor,proto,fn 1 "resize" 1],()⟩,
    slots:=[(2,.plain),(3,.ctor),(4,.plain),(5,.builtIn)]}

def resizeType : Option Text := do
  let .object id ← staticRead world.heap 2 (key "ArrayBuffer") | none
  let .object proto ← staticRead world.heap id (key "prototype") | none
  let method ← staticRead world.heap proto (key "resize")
  return ascii (world.typeof method)

def ReadAt (id : ObjectId) (name : String) (value : V) : Prop :=
  ∀ ops, Get ops world.heap id (key name) (.object id) world.heap.nodes.length
    (.normal value,world.heap)

structure Installed : Prop where
  ctor : ReadAt 2 "ArrayBuffer" (.object 3)
  proto : ReadAt 3 "prototype" (.object 4)
  resize : ReadAt 4 "resize" (.object 5)
  callable : (world.role 5).callable = true
  type : resizeType = some (ascii "function")

theorem installed : Installed := ⟨static_get rfl,static_get rfl,static_get rfl,rfl,rfl⟩

def Program.ready (p : Program) : Bool :=
  let yes := match p.setup.resizeType with
    | none => true
    | some t => decide (resizeType = some t)
  yes && decide (3 ≤ p.setup.capacity ∧ p.setup.capacity ≤ 8 ∧
    0 < p.shrink.attempt.size ∧ p.shrink.attempt.size ≤ 3 ∧
    3 ≤ p.grow.attempt.size ∧ p.grow.attempt.size ≤ p.setup.capacity)

structure Ready (p : Program) : Prop where
  builtin : Installed
  asserted : ∀ x, p.setup.resizeType = some x → resizeType = some x
  limits : 3 ≤ p.setup.capacity ∧ p.setup.capacity ≤ 8 ∧
    0 < p.shrink.attempt.size ∧ p.shrink.attempt.size ≤ 3 ∧
    3 ≤ p.grow.attempt.size ∧ p.grow.attempt.size ≤ p.setup.capacity

variable {p : Program}

theorem ready_iff : p.ready = true ↔ Ready p := by
  rw [Program.ready]
  dsimp only
  rw [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨yes,limits⟩
    refine ⟨installed,?_,limits⟩
    intro x expected
    rw [expected] at yes
    exact of_decide_eq_true yes
  · intro ok
    refine ⟨?_,ok.limits⟩
    cases expected : p.setup.resizeType with
    | none => rfl
    | some x => exact decide_eq_true (ok.asserted x expected)

theorem Ready.size (ok : Ready p) (a b : Bool) (z : Trail State) :
    (p.second a b z).size ≤ 3 := by
  change (if a then p.shrink.attempt.size else 3) ≤ 3
  cases a
  · exact Nat.le_refl _
  · exact ok.limits.2.2.2.1
end JsProof.Test262.IteratorAttempt

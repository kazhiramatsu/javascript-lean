import FlowGeneratorMetaDriver
import Test262AsyncMeta

/-!
Allocate the receiver array left-to-right before calling the method.
Keep the actual array and post-allocation heap. Identity of the method
is inferred from the successful calls on a non-empty receiver list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncMetaComposition
open Values (Datum)
open Objects (ObjectId Object Key Descriptor)
open GeneratorMeta (World V Command Event)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open GeneratorMetaComposition (Code driver driver_iff)
open AsyncMeta (Policy Input ObservedLoop)

def allocate : Input → Code V
  | .freshObject => GeneratorMetaComposition.literal none
  | .freshSymbol => .read fun h =>
    .write {h with symbol := h.symbol+1} (.done (.symbol h.symbol))
  | .plain v => .done (.primitive v)

def inputs (xs : List Input) : Code (List V) := Flow.Events.compile allocate xs

def visit (f : V) : List V → Code Unit
  | [] => .done ()
  | v :: vs => .read fun _ => fetch (AsyncMeta.callSelf f v) fun actual =>
    insist (Properties.same actual v) (visit f vs)

def loop : Option (List Input) → Code (List V)
  | none => .done []
  | some xs => .read fun s => fetch (s.read AsyncMeta.loopBinding) fun f =>
    insist (!xs.isEmpty) <|
      (inputs xs).bind fun vs => (visit f vs).bind fun _ => .done vs

theorem allocate_eq (x : Input) (h : World) :
    effect (allocate x) h = some (x.allocate h) := by
  cases x <;> rfl

theorem inputs_eq (xs : List Input) (s : World) :
    effect (inputs xs) s = some (AsyncMeta.inputs s xs) := by
  unfold inputs
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [Flow.Events.compile,Flow.Linear.sequence,allocate_eq]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.sequence,ih]
    rfl

theorem visit_eq (f : V) (vs : List V) (s : World) :
    effect (visit f vs) s = if AsyncMeta.compareAll f vs then some ((),s) else none := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [visit,effect,AsyncMeta.compareAll]
    cases AsyncMeta.callSelf f v with
    | none => rfl
    | some actual =>
      change effect (insist (Properties.same actual v) (visit f vs)) s =
        if Properties.same actual v && AsyncMeta.compareAll f vs then some ((),s) else none
      cases Properties.same actual v with
      | false => rfl
      | true => exact ih

theorem loop_eq (xs : Option (List Input)) (s : World) :
    effect (loop xs) s =
      if AsyncMeta.loopCheck s xs then some (AsyncMeta.inputs s (xs.getD [])) else none := by
  cases xs with
  | none => rfl
  | some xs =>
    rw [loop,effect,AsyncMeta.loopCheck]
    cases s.read AsyncMeta.loopBinding with
    | none => rfl
    | some f =>
      dsimp only [fetch]
      cases xs.isEmpty with
      | true => rfl
      | false =>
        rw [insist,ite_eq_left (by rfl : (!false) = true),Flow.Linear.sequence,inputs_eq]
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [Flow.Linear.sequence,visit_eq]
        change _ = if AsyncMeta.compareAll f (AsyncMeta.inputs s xs).1 then
          some (AsyncMeta.inputs s xs) else none
        cases AsyncMeta.compareAll f (AsyncMeta.inputs s xs).1 <;> rfl

theorem loop_iff {xs : Option (List Input)} {s t : World} {vs : List V} :
    Runs machine (loop xs) s vs t ↔
      ObservedLoop s xs ∧ AsyncMeta.inputs s (xs.getD []) = (vs,t) := by
  rw [Flow.Linear.runs_iff,loop_eq,← AsyncMeta.loop_iff]
  cases AsyncMeta.loopCheck s xs with
  | false =>
    constructor
    · intro bad; cases bad
    · intro bad; cases bad.1
  | true => exact ⟨fun h => ⟨rfl,Option.some.inj h⟩,fun h => congrArg some h.2⟩

end JsProof.Test262.AsyncMetaComposition

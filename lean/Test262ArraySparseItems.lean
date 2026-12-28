import Test262ArraySparseRead

/-!
Every occurrence of new Object() runs the direct constructor branch
of §20.1.1.1. Carry the growing heap across element initializers.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparse
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayCallback.Gap (Replayed)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells (wrappers)
def values (h : Memory) : List Item → List V × Memory
  | [] => ([],h)
  | .atom d::xs =>
    let (vs,t) := values h xs
    (.primitive d::vs,t)
  | .emptyObject::xs =>
    let (i,u) := h.allocate plain
    let (vs,t) := values u xs
    (.object i::vs,t)

inductive Produced : Memory → List Item → List V → Memory → Prop
  | nil : Produced h [] [] h
  | atom : Produced h xs vs t → Produced h (.atom d::xs) (.primitive d::vs) t
  | fresh : Boxing.Executes wrappers h .construct .undef ⟨.normal i,u,[]⟩ →
      Boxing.New h plain i u → Produced u xs vs t →
      Produced h (.emptyObject::xs) (.object i::vs) t

theorem constructed (h : Memory) (xs : List Item) :
    Produced h xs (values h xs).1 (values h xs).2 := by
  induction xs generalizing h with
  | nil => exact .nil
  | cons x xs ih =>
    cases x with
    | atom => exact .atom (ih h)
    | emptyObject =>
      exact .fresh (Boxing.run_iff.mp rfl) (Boxing.allocated_new h root).1
        (ih (h.allocate plain).2)

variable {xs : List Item} {vs : List V} {h t : Memory}

theorem Produced.length (ok : Produced h xs vs t) : vs.length = xs.length := by
  induction ok with
  | nil => rfl
  | atom _ ih | fresh _ _ _ ih => exact congrArg Nat.succ ih

theorem Produced.preserves {i o} (ok : Produced h xs vs t) (before : h.node i = some o) :
    t.node i = some o := by
  induction ok with
  | nil => exact before
  | atom _ ih => exact ih before
  | fresh _ creates _ ih => exact ih (creates.kept _ _ before)

theorem Produced.distinct {i o} (ok : Produced h xs vs t) (before : h.node i = some o) :
    ∀ k, Arrays.slot (vs.map some) k ≠ some (.object i) := by
  induction ok with
  | nil => intro k bad; cases k <;> cases bad
  | atom _ ih =>
    intro k
    cases k with
    | zero => intro bad; cases bad
    | succ k => exact ih before k
  | fresh _ creates _ ih =>
    intro k
    cases k with
    | zero =>
      intro bad
      have same := Value.object.inj (Option.some.inj bad)
      have missing := creates.fresh
      rw [same,before] at missing
      cases missing
    | succ k => exact ih (creates.kept _ _ before) k
end JsProof.Test262.ArraySparse

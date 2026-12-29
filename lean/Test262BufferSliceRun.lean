import Test262BufferSliceCall

/-!
All checks are ordered. A successful slice contributes exactly one new identity each time.
A type error on a borrowed call never observes or advances the ordinary allocation trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferSlice
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers

open JsProof.Objects.Buffers.Slice


def trace (s : Bool) (n : Nat) : List Trial → Store → Option (List Hit × Store)
  | [], h => some ([],h)
  | t :: ts, h =>
    match step s n t h with
    | none => none
    | some (r,u) => (trace s n ts u).map fun y => (r :: y.1,y.2)

inductive Calls (s : Bool) (n : Nat) :
    List Trial → Store → List Hit × Store → Prop where
  | nil : Calls s n [] h ([],h)
  | cons : Step s n t h (r,u) → Calls s n ts u (rs,v) →
      Calls s n (t :: ts) h (r :: rs,v)

theorem trace_iff : trace s n ts h = some out ↔ Calls s n ts h out := by
  constructor
  · intro ok
    induction ts generalizing h out with
    | nil => cases ok;exact .nil
    | cons t ts ih =>
      rw [trace] at ok
      split at ok
      · cases ok
      · rename_i r u success
        cases tail : trace s n ts u with
        | none => rw [tail] at ok; cases ok
        | some pair =>
          obtain ⟨rs,v⟩ := pair
          rw [tail] at ok
          cases ok
          exact .cons (step_iff.mp success) (ih tail)
  · intro seen
    induction seen with
    | nil => rfl
    | cons step _ ih =>
      rw [trace,step_iff.mpr step]
      dsimp only
      rw [ih]
      rfl

theorem Calls.count {s n ts h out} (seen : Calls s n ts h out) :
    out.1.length = ts.length := by
  induction seen with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

/-- The kth result is the next live object, independent of all prior byte lengths. -/
inductive Fresh : Nat → List Hit → Prop where
  | endOf : Fresh i []
  | next {r : Hit} : r.block.id = i → Fresh (i+1) tail → Fresh i (r :: tail)

theorem Calls.fresh {s n ts h out} (seen : Calls s n ts h out) {more}
    (origin : h = extended more) : Fresh h.nodes.length out.1 := by
  induction seen generalizing more with
  | nil => exact .endOf
  | @cons t h r u ts rs v call _ ih =>
    subst h
    obtain ⟨now,_,after⟩ := call.fresh
    refine .next now ?_
    change u = _ at after
    have next := ih after
    rw [after] at next
    have size : (extended (more ++ [{prototype := some 2}])).nodes.length =
        (extended more).nodes.length + 1 := by
      unfold extended
      dsimp only
      rw [← List.append_assoc,List.length_append]
      rfl
    rw [size] at next
    exact next

inductive Record where
  | property
  | rejected (rs : List Receiver)
  | returned (history : List Hit × Store)
  deriving Repr, DecidableEq, Lean.ToExpr

def Record.count : Record → Nat
  | .property => 1
  | .rejected rs => rs.length
  | .returned r => r.1.length

def run (_strict : Bool) : Program → Option Record
  | .property s => if openMethod s then some .property else none
  | .throws s rs =>
    if rs.all (fun r => (borrowed s r).isSome) then some (.rejected rs) else none
  | .slices s n ts => (trace s n ts initial).map Record.returned

inductive Runs (_strict : Bool) : Program → Record → Prop where
  | property : openMethod s = true → Runs _strict (.property s) .property
  | throws : (∀ r ∈ rs, (borrowed s r).isSome = true) → Runs _strict (.throws s rs) (.rejected rs)
  | slices : Calls s n ts initial out → Runs _strict (.slices s n ts) (.returned out)

theorem run_iff {strict p out} : run strict p = some out ↔ Runs strict p out := by
  constructor
  · intro ok
    cases p with
    | property s => rw [run,extensible] at ok;cases ok;exact .property (extensible s)
    | throws s rs =>
      rw [run] at ok
      split at ok
      · rename_i yes
        cases ok
        exact .throws ((checked_all _ _).mp yes)
      · cases ok
    | slices s n ts =>
      rw [run] at ok
      cases eq : trace s n ts initial with
      | none => rw [eq] at ok;cases ok
      | some p => rw [eq] at ok;cases ok;exact .slices (trace_iff.mp eq)
  · intro yes
    cases yes with
    | property ok => rw [run,ite_eq_left ok]
    | throws all => rw [run];exact ite_eq_left ((checked_all _ _).mpr all)
    | slices history => rw [run,trace_iff.mpr history];rfl

theorem Runs.count {strict p out} (done : Runs strict p out) :
    out.count = p.count := by
  cases done with
  | property | throws => rfl
  | slices history => exact history.count

theorem Runs.distinct {strict s n ts out}
    (done : Runs strict (.slices s n ts) (.returned out)) :
    Fresh initial.nodes.length out.1 := by
  cases done with
  | slices history => exact history.fresh (more := []) rfl

end JsProof.Test262.BufferSlice

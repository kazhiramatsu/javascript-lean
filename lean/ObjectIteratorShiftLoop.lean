import ObjectIteratorShift

/-! A synchronous for-of loop over array values. Each iteration obtains
one result and executes the body before the next call. An unused suffix
of the comparison array is unobservable. Only passing loops are certified. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Iteration.Shift
open Indexed (Layout World)
variable {S : Type}

def shiftKey := Key.string [115,104,105,102,116]

def drain (p : Layout) (method other : ObjectId) : Nat → World S → Option (World S)
  | 0,_ => none
  | n+1,w => do
    let (j,t) ← Indexed.next (Indexed.plain p) w
    let .primitive (.flag done) ← Indexed.read t.heap j IteratorResult.doneKey | none
    if done then return t
    let item ← Indexed.read t.heap j IteratorResult.valueKey
    let fn ← Indexed.read t.heap other shiftKey
    if fn ≠ .object method then none else
      let (expect,h) ← shift t.heap other
      if item = expect then drain p method other n {t with heap := h} else none

def Read (h : Heap S) (i : ObjectId) (k : Key) (v : Value) :=
  ∀ call, Get call h i k (.object i) h.nodes.length (.normal v,h)

inductive Loop (p : Layout) (method other : ObjectId) : World S → World S → Prop where
  | stop {w t j} :
    Indexed.Step (Indexed.plain p) w (j,t) →
    Read t.heap j IteratorResult.doneKey (.primitive (.flag true)) →
    Loop p method other w t
  | more {w t j item h out} :
    Indexed.Step (Indexed.plain p) w (j,t) →
    Read t.heap j IteratorResult.doneKey (.primitive (.flag false)) →
    Read t.heap j IteratorResult.valueKey item →
    Read t.heap other shiftKey (.object method) →
    Shifted t.heap other item h →
    Loop p method other {t with heap := h} out →
    Loop p method other w out

theorem loop {p method other n} {w out : World S}
    (ok : drain p method other n w = some out) : Loop p method other w out := by
  induction n generalizing w with
  | zero => cases ok
  | succ n ih =>
    rw [drain] at ok
    obtain ⟨⟨j,t⟩,step,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨d,done,rest⟩ := Assign.bind_some_iff.mp rest
    have nextStep := Indexed.step_iff.mp step
    cases d with
    | primitive d =>
      cases d with
      | flag f =>
        cases f with
        | true =>
          cases rest
          exact .stop nextStep (Indexed.get_data done)
        | false =>
          dsimp only at rest
          obtain ⟨item,value,rest⟩ := Assign.bind_some_iff.mp rest
          obtain ⟨fn,read,rest⟩ := Assign.bind_some_iff.mp rest
          split at rest
          · cases rest
          · next notWrong =>
            have actual := Decidable.of_not_not notWrong
            rw [actual] at read
            obtain ⟨⟨x,h⟩,ran,rest⟩ := Assign.bind_some_iff.mp rest
            dsimp only at rest
            split at rest
            · next eq =>
              subst x
              exact .more nextStep (Indexed.get_data done) (Indexed.get_data value)
                (Indexed.get_data read) (shifted ran) (ih rest)
            · cases rest
      | _ => cases rest
    | _ => cases rest

end JsProof.Objects.Iteration.Shift

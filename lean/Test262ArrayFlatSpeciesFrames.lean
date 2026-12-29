import Test262ArrayFlatSpecies

/-!
Split successive calls to flatMap at full heap boundaries. The proposed
frames are untrusted. The kernel equates each one with the result of the
preceding step, including the receiver, every object, callback state and
all remaining getter checks. Composition recovers the original verifier.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ArrayFlatSpecies
open Values Objects IteratorCells GeneratorMeta

deriving instance Lean.ToExpr for Iteration.Indexed.Cursor
deriving instance Lean.ToExpr for IteratorCells.Iterator
deriving instance Lean.ToExpr for IteratorCells.State

structure Frame where
  first : Bool
  receiver : ObjectId
  heap : Memory
  remaining : List Getter
  deriving Lean.ToExpr

abbrev Boundary := Option Frame

def enter : Program → Option Boundary
  | .getters items want gs => do
    let (i,h) ← input initial items
    let (owner,t) := h.allocate plain
    let u ← cycle t i (.object owner) (direct true) (.array want)
    return some ⟨true,i,u,gs⟩
  | _ => some none

def advance : Boundary → Option Boundary
  | some ⟨first,i,h,g::gs⟩ => do
    let t ← g.run first i h
    return some ⟨false,i,t,gs⟩
  | b => some b

def resume (p : Program) : Boundary → Option Memory
  | none => run p
  | some ⟨first,i,h,gs⟩ => sequence first i h gs

def finish (p : Program) (b : Boundary) :=
  decide (p.flavor = .compare) && (resume p b).isSome

theorem enter_ok {p : Program} {a : Boundary} (eq : enter p = some a) :
    run p = resume p a := by
  cases p with
  | primitive | custom => cases eq; rfl
  | getters items want gs =>
    obtain ⟨⟨i,h⟩,made,ok⟩ := unpack eq
    obtain ⟨u,started,ok⟩ := unpack ok
    cases ok
    change getters items want gs = _
    simp only [getters, made, bind, Option.bind, Heap.allocate, started, resume]

theorem advance_ok (p : Program) {a b : Boundary} (eq : advance a = some b) :
    resume p a = resume p b := by
  cases a with
  | none => cases eq; rfl
  | some a =>
    obtain ⟨first,i,h,gs⟩ := a
    cases gs with
    | nil => cases eq; rfl
    | cons g gs =>
      obtain ⟨t,ran,ok⟩ := unpack eq
      cases ok
      change (g.run first i h).bind (fun u => sequence false i u gs) = sequence false i t gs
      rw [ran]
      rfl

theorem join {p : Program} {a b c : Boundary} (first : enter p = some a)
    (next : advance a = some b) (last : advance b = some c)
    (ok : finish p c = true) : verify .compare p = true := by
  unfold verify
  rw [enter_ok first, advance_ok p next, advance_ok p last]
  exact ok

theorem start_run (p : Program) : run p = (enter p).bind (resume p) := by
  cases p with
  | primitive | custom => rfl
  | getters items want gs =>
    cases made : input initial items with
    | none => simp only [run,getters,enter,made,bind,Option.bind]
    | some r =>
      obtain ⟨i,h⟩ := r
      cases hit : cycle (h.allocate IteratorCells.plain).2 i (.object (h.allocate IteratorCells.plain).1)
          (direct true) (.array want) <;>
        simp only [run,getters,enter,made,bind,Option.bind,hit,pure,Pure.pure,resume] <;> rfl

theorem resume_run (p : Program) (a : Boundary) :
    resume p a = (advance a).bind (resume p) := by
  cases a with
  | none => rfl
  | some a =>
    obtain ⟨first,i,h,gs⟩ := a
    cases gs with
    | nil => rfl
    | cons g gs =>
      cases ran : g.run first i h <;>
        simp only [advance,resume,sequence,ran,bind,Option.bind,pure,Pure.pure] <;> rfl

theorem in_parts (p : Program) :
    verify .compare p = true ↔
      ∃ a b c, enter p = some a ∧ advance a = some b ∧ advance b = some c ∧ finish p c = true := by
  constructor
  · intro ok
    unfold verify at ok
    rw [start_run] at ok
    cases first : enter p with
    | none => rw [first] at ok; simp at ok
    | some a =>
      rw [first, Option.bind_some, resume_run p a] at ok
      cases next : advance a with
      | none => rw [next] at ok; simp at ok
      | some b =>
        rw [next, Option.bind_some, resume_run p b] at ok
        cases last : advance b with
        | none => rw [last] at ok; simp at ok
        | some c =>
          rw [last, Option.bind_some] at ok
          exact ⟨a,b,c,rfl,next,last,ok⟩
  · rintro ⟨_,_,_,first,next,last,ok⟩
    exact join first next last ok

theorem unique_frames {p : Program} {a b c x y z : Boundary}
    (first : enter p = some a) (next : advance a = some b) (last : advance b = some c)
    (alt : enter p = some x) (more : advance x = some y) (final : advance y = some z) :
    a = x ∧ b = y ∧ c = z := by
  have h := Option.some.inj (first.symm.trans alt)
  subst x
  have h := Option.some.inj (next.symm.trans more)
  subst y
  exact ⟨rfl,rfl,Option.some.inj (last.symm.trans final)⟩

end JsProof.Test262.ArrayFlatSpecies

import Test262Class

/- Pairing complementary declarations preserves one private name. A
   setter closure writes the sole captured var in the shared store. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes
open Values Objects

theorem merge_pair (name : String) (getter setter : ObjectId) (rest : List (String × Slot)) :
    mergeSlot name (.setter setter) ((name,.getter getter)::rest) =
      some ((name,.accessor getter setter)::rest) ∧
    mergeSlot name (.getter getter) ((name,.setter setter)::rest) =
      some ((name,.accessor getter setter)::rest) := by
  simp only [mergeSlot,ite_true]
  exact ⟨rfl,rfl⟩

theorem incompatible_pair (name : String) (g s : ObjectId) (rest : List (String × Slot)) :
    mergeSlot name (.getter g) ((name,.getter s)::rest) = none ∧
    mergeSlot name (.setter s) ((name,.setter g)::rest) = none ∧
    mergeSlot name (.setter s) ((name,.method g)::rest) = none ∧
    mergeSlot name (.getter g) ((name,.accessor g s)::rest) = none := by
  simp only [mergeSlot,ite_true]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem merged_getter (name : String) (getter setter : ObjectId) (before : List (String × Slot))
    (rest : List (String × Slot)) (fresh : lookup name before = none) :
    mergeSlot name (.getter getter) (before ++ (name,.setter setter)::rest) =
      some (before ++ (name,.accessor getter setter)::rest) := by
  induction before with
  | nil => exact (merge_pair name getter setter rest).2
  | cons entry xs ih =>
    obtain ⟨label,slot⟩ := entry
    by_cases same : name = label
    · simp only [lookup,ite_eq_left same] at fresh
      cases fresh
    · simp only [lookup,ite_eq_right same] at fresh
      simp only [List.cons_append,mergeSlot,ite_eq_right same,ih fresh]
      rfl

theorem merged_setter (name : String) (getter setter : ObjectId) (before : List (String × Slot))
    (rest : List (String × Slot)) (fresh : lookup name before = none) :
    mergeSlot name (.setter setter) (before ++ (name,.getter getter)::rest) =
      some (before ++ (name,.accessor getter setter)::rest) := by
  induction before with
  | nil => exact (merge_pair name getter setter rest).1
  | cons entry xs ih =>
    obtain ⟨label,slot⟩ := entry
    by_cases same : name = label
    · simp only [lookup,ite_eq_left same] at fresh
      cases fresh
    · simp only [lookup,ite_eq_right same] at fresh
      simp only [List.cons_append,mergeSlot,ite_eq_right same,ih fresh]
      rfl

def saved (h : Store) (v : Datum) : Store := {h with extra := {h.extra with cell := v}}

def captureBody : Body := {effect := some (.capture .parameter)}

theorem capture_call (n : Nat) (h : Store) (owner receiver setter : ObjectId) (v : Datum)
    (closed : lookup setter h.extra.functions = some ⟨owner,captureBody⟩) :
    applyCode (n+1) setter receiver v h = some (.normal .undef,saved h v) := by
  rw [lexical_receiver n h setter receiver v _ closed]
  rfl

theorem accessor_effect (n : Nat) (h : Store) (a : Address) (getter setter : ObjectId) (v : Datum)
    (pair : findSlot h a = some (.accessor getter setter))
    (closed : lookup setter h.extra.functions = some ⟨a.owner,captureBody⟩) :
    privateWrite (applyCode (n+1)) h a v = some (.normal v,saved h v) ∧
    privateRead (applyCode (n+1)) (saved h v) a =
      applyCode (n+1) getter a.receiver .undef (saved h v) ∧
    observe (applyCode (n+1)) (saved h v) (.captured v) =
      some (.assertion (some true) v v,saved h v) := by
  refine ⟨?_,?_,rfl⟩
  · simp only [privateWrite,pair,capture_call n h a.owner a.receiver setter v closed]
    rfl
  · have still : findSlot (saved h v) a = some (.accessor getter setter) := pair
    rw [privateRead,still]

theorem captured_visible (f : Apply) (h : Store) (v w : Datum) (final : Store) :
    Completes f (saved h v) [.captured w] final ↔ v = w ∧ saved h v = final := by
  rw [← steps_iff]
  by_cases same : v = w
  · subst w
    have ok : Observation.accepts (.assertion (some true) v v) = true :=
      (Observation.accepts_iff _).mpr (.assertion (.sameValue ((Harness.same_iff _ _).mpr rfl)))
    have hit : observe f (saved h v) (.captured v) =
        some (.assertion (some true) v v,saved h v) := rfl
    simp only [steps,hit,Option.bind_eq_bind,Option.bind_some,ok]
    exact ⟨fun eq => ⟨True.intro,Option.some.inj eq⟩,fun both => congrArg some both.2⟩
  · have bad : Observation.accepts (.assertion (some true) v w) = false := by
      simp only [Observation.accepts,Harness.accepts,decide_eq_false same]
      rfl
    have hit : observe f (saved h v) (.captured w) =
        some (.assertion (some true) v w,saved h v) := rfl
    simp only [steps,hit,Option.bind_eq_bind,Option.bind_some,bad]
    constructor
    · intro eq; cases eq
    · intro both; exact False.elim (same both.1)

end JsProof.Test262.Classes

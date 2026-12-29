import ObjectModel

/-!
Contracts for the normal and throwing fragment of ECMA-262 §6.2.4.
The state can be a Heap or an interpreter frame. A missing answer
cannot witness a postcondition, including a postcondition for errors.
The caller can name the initial state in its pre- and postconditions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.Logic

abbrev Action (W A : Type) := W → Option (Completion A × W)
abbrev Post (W A : Type) := Completion A → W → Prop

variable {W A B C : Type}

def wp (x : Action W A) (q : Post W A) (s : W) : Prop :=
  ∃ c t, x s = some (c,t) ∧ q c t

def Triple (p : W → Prop) (x : Action W A) (q : Post W A) :=
  ∀ s, p s → wp x q s

/-- Preservation alone never asserts that evaluation is supported. -/
def Preserves (x : Action W A) (i : W → Prop) :=
  ∀ s c t, i s → x s = some (c,t) → i t

def pure (v : A) : Action W A := fun s => some (.normal v,s)

/-- Run the continuation only when the first action completed normally.
The state at the point of an exception is preserved. -/
def bind (x : Action W A) (k : A → Action W B) : Action W B := fun s =>
  match x s with
  | none => none
  | some (.normal a,t) => k a t
  | some (.typeError,t) => some (.typeError,t)
  | some (.throwValue v,t) => some (.throwValue v,t)

/-- Intermediate condition at an action boundary. -/
def next (k : A → Action W B) (q : Post W B) : Post W A
  | .normal a,t => wp (k a) q t
  | .typeError,t => q .typeError t
  | .throwValue e,t => q (.throwValue e) t

variable {x : Action W A} {k : A → Action W B} {p i : W → Prop}
  {q : Post W A} {r : Post W B} {s t : W} {c : Completion A}

theorem wp.of_result (h : x s = some (c,t)) : wp x q s ↔ q c t := by
  constructor
  · rintro ⟨d,u,eq,ok⟩
    cases Option.some.inj (h.symm.trans eq)
    exact ok
  · exact fun ok => ⟨_,_,h,ok⟩

theorem wp.unsupported (h : x s = none) : ¬ wp x q s := by
  rintro ⟨_,_,eq,_⟩
  rw [h] at eq
  cases eq

theorem wp.bind_iff : wp (bind x k) r s ↔ wp x (next k r) s := by
  cases h : x s with
  | none =>
    have empty : bind x k s = none := by rw [bind,h]
    exact ⟨fun a => False.elim (wp.unsupported empty a),
      fun a => False.elim (wp.unsupported h a)⟩
  | some out =>
    obtain ⟨a,t⟩ := out
    rw [wp.of_result h]
    cases a with
    | normal v =>
      have same : bind x k s = k v t := by rw [bind,h]
      unfold wp
      rw [same]
      rfl
    | typeError =>
      exact wp.of_result (show bind x k s = some (.typeError,t) by rw [bind,h])
    | throwValue v =>
      exact wp.of_result (show bind x k s = some (.throwValue v,t) by rw [bind,h])

theorem Triple.bind_iff : Triple p (bind x k) r ↔ Triple p x (next k r) :=
  ⟨fun a u pre => wp.bind_iff.mp (a u pre),fun a u pre => wp.bind_iff.mpr (a u pre)⟩

theorem Triple.consequence {p' : W → Prop} {q' : Post W A} (h : Triple p x q)
    (weaken : ∀ u, p' u → p u) (strengthen : ∀ a u, q a u → q' a u) : Triple p' x q' := by
  intro u pre
  obtain ⟨a,v,eq,out⟩ := h u (weaken u pre)
  exact ⟨_,_,eq,strengthen a v out⟩

theorem Triple.result (h : Triple p x q) (pre : p s) (eq : x s = some (c,t)) : q c t :=
  (wp.of_result eq).mp (h s pre)

theorem Triple.bind (h : Triple p x q)
    (normal : ∀ a, Triple (q (.normal a)) (k a) r)
    (type : ∀ u, q .typeError u → r .typeError u)
    (thrown : ∀ e u, q (.throwValue e) u → r (.throwValue e) u) :
    Triple p (Logic.bind x k) r := by
  apply Triple.bind_iff.mpr
  apply h.consequence (fun _ pre => pre)
  intro a u ok
  cases a with
  | normal v => exact normal v u ok
  | typeError => exact type u ok
  | throwValue e => exact thrown e u ok

theorem Triple.frame (h : Triple p x q) (stable : Preserves x i) :
    Triple (fun u => p u ∧ i u) x (fun a u => q a u ∧ i u) := by
  rintro u ⟨pre,inv⟩
  obtain ⟨a,v,eq,out⟩ := h u pre
  exact ⟨a,v,eq,out,stable _ _ _ inv eq⟩

theorem Preserves.bind (h : Preserves x i) (rest : ∀ a, Preserves (k a) i) :
    Preserves (Logic.bind x k) i := by
  intro u b v inv eq
  unfold Logic.bind at eq
  cases a : x u with
  | none => rw [a] at eq; cases eq
  | some out =>
    obtain ⟨d,t⟩ := out
    rw [a] at eq
    have middle := h _ _ _ inv a
    cases d with
    | normal y => exact rest _ _ _ _ middle eq
    | typeError | throwValue => cases eq; exact middle

theorem bind_assoc (f : B → Action W C) (u : W) :
    bind (bind x k) f u = bind x (fun a => bind (k a) f) u := by
  unfold bind
  cases x u with
  | none => rfl
  | some z => obtain ⟨a,t⟩ := z; cases a <;> rfl

theorem pure_left (a : A) (u : W) : bind (pure a) k u = k a u := rfl

theorem pure_right (u : W) : bind x pure u = x u := by
  unfold bind
  cases x u with
  | none => rfl
  | some z => obtain ⟨a,t⟩ := z; cases a <;> rfl

end JsProof.Objects.Logic

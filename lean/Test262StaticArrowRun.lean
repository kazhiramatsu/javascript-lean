import Test262StaticArrowHeap

/-!
An expression statement evaluates the closure and discards it. A call would enter the supplied body semantics and may throw, which prevents outer class binding initialization. Discarded closure creation has the same external effect for all possible bodies.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StaticArrow
open JsProof.Objects (Heap Outcome)
abbrev V := Objects.Value

variable {S : Type}

inductive Use where
  | discarded
  | called

abbrev Invoke (S : Type) := Closure S → Option (Outcome S V)

def evaluate (invoke : Invoke S) (use : Use) (s : Static S) (b : Binding) :
    Option (Outcome S V) :=
  let f := create s b
  match use with
  | .discarded => some (.normal (.object f.id),f.heap)
  | .called => invoke f

def initializer (invoke : Invoke S) (use : Use) (s : Static S) (b : Binding) :
    Option (Outcome S V) := do
  let (r,t) ← evaluate invoke use s b
  match r with
  | .normal _ => pure (.normal .undef,t)
  | .typeError => pure (.typeError,t)
  | .throwValue x => pure (.throwValue x,t)

structure End (S : Type) where
  heap : Heap S
  globalBinding : Option Nat
  completion : Objects.Completion V

def declare (invoke : Invoke S) (use : Use) (h : Heap S) (b : Binding) :
    Option (End S) := do
  let s := prepare h
  let (r,t) ← initializer invoke use s b
  match r with
  | .normal _ => pure ⟨t,some s.classInfo.ctor,.normal .undef⟩
  | .typeError | .throwValue _ => pure ⟨t,none,r⟩

def done (h : Heap S) (b : Binding) : End S :=
  ⟨(create (prepare h) b).heap,some (attach h).ctor,.normal .undef⟩

theorem uncalled (h : Heap S) (b : Binding) (invoke : Invoke S) :
    declare invoke .discarded h b = some (done h b) := rfl

theorem no_binding_on_throw {h : Heap S} {b invoke v t}
    (raises : invoke (create (prepare h) b) = some (.throwValue v,t)) :
    declare invoke .called h b = some ⟨t,none,.throwValue v⟩ := by
  simp only [declare,initializer,evaluate]
  rw [raises]
  rfl

theorem independent (h : Heap S) (b c : Binding) (f g : Invoke S) :
    declare f .discarded h b = declare g .discarded h c ∧
    (done h b).heap.extra = h.extra ∧
    ∀ i o, h.node i = some o → (done h b).heap.node i = some o :=
  ⟨rfl,rfl,fun _ _ old => prior_unchanged old b⟩

def ObservedIn (draft : Bool) (p : Program) :=
  p.binding.draftOnly = draft ∧ p.zone = .ordinary ∧
  ∀ (h : Heap Unit) (invoke : Invoke Unit),
    declare invoke .discarded h p.binding = some (done h p.binding) ∧
    (done h p.binding).globalBinding = some (attach h).ctor ∧
    (done h p.binding).completion = .normal .undef ∧
    ∀ i o, h.node i = some o → (done h p.binding).heap.node i = some o

def checkIn (draft : Bool) (p : Program) :=
  belongs draft p && legal .script p.zone p.binding

theorem checkIn_iff {d p} : checkIn d p = true ↔ ObservedIn d p := by
  rw [checkIn,Bool.and_eq_true,legal_iff]
  constructor
  · rintro ⟨hit,_,ok⟩
    exact ⟨of_decide_eq_true hit,ok,fun h invoke =>
      ⟨uncalled h p.binding invoke,rfl,rfl,fun _ _ old => prior_unchanged old p.binding⟩⟩
  · rintro ⟨edition,ok,_⟩
    exact ⟨decide_eq_true edition,rfl,ok⟩

end JsProof.Test262.StaticArrow

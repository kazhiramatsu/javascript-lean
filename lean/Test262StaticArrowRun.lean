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
  completion : Objects.Completion (Option V)

def declare (invoke : Invoke S) (use : Use) (h : Heap S) (b : Binding) :
    Option (End S) := do
  let s := prepare h
  let (r,t) ← initializer invoke use s b
  match r with
  | .normal _ => pure ⟨t,some s.classInfo.ctor,.normal none⟩
  | .typeError => pure ⟨t,none,.typeError⟩
  | .throwValue e => pure ⟨t,none,.throwValue e⟩

def done (h : Heap S) (b : Binding) : End S :=
  ⟨(create (prepare h) b).heap,some (attach h).ctor,.normal none⟩

/-- A StatementList carries its prefix's last value over the empty slot of
a declaration. Explicit undefined and an abrupt result both survive. -/
def appendValue (previous : Option V) : Objects.Completion (Option V) →
    Objects.Completion (Option V)
  | .normal none => .normal previous
  | r => r

def finishScript : Objects.Completion (Option V) → Objects.Completion V
  | .normal slot => .normal (slot.getD .undef)
  | .throwValue x => .throwValue x
  | .typeError => .typeError

def directive (strict : Bool) : Option V :=
  if strict then some (GeneratorMeta.str "use strict") else none

def scriptEnd (strict : Bool) (x : End S) :=
  finishScript (appendValue (directive strict) x.completion)

def expected (strict : Bool) : V :=
  if strict then GeneratorMeta.str "use strict" else .undef

theorem empty_slot (previous : Option V) :
    finishScript (appendValue previous (.normal none)) = .normal (previous.getD .undef) := rfl

theorem explicit_slot (previous : Option V) (v : V) :
    finishScript (appendValue previous (.normal (some v))) = .normal v := rfl

theorem preserve_throw (previous : Option V) (e : V) :
    finishScript (appendValue previous (.throwValue e)) = .throwValue e := rfl

theorem revealed (h : Heap S) (b : Binding) (strict : Bool) :
    scriptEnd strict (done h b) = .normal (expected strict) := by
  cases strict <;> rfl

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
    (done h p.binding).completion = .normal none ∧
    (∀ strict, scriptEnd strict (done h p.binding) = .normal (expected strict)) ∧
    ∀ i o, h.node i = some o → (done h p.binding).heap.node i = some o

def checkIn (draft : Bool) (p : Program) :=
  belongs draft p && legal .script p.zone p.binding

theorem checkIn_iff {d p} : checkIn d p = true ↔ ObservedIn d p := by
  rw [checkIn,Bool.and_eq_true,legal_iff]
  constructor
  · rintro ⟨hit,_,ok⟩
    exact ⟨of_decide_eq_true hit,ok,fun h invoke =>
      ⟨uncalled h p.binding invoke,rfl,rfl,revealed h p.binding,fun _ _ old => prior_unchanged old p.binding⟩⟩
  · rintro ⟨edition,ok,_⟩
    exact ⟨decide_eq_true edition,rfl,ok⟩

def Reading (strict : Bool) (p : Program) : Prop :=
  ∀ (h : Heap Unit) (invoke : Invoke Unit), ∃ t,
    declare invoke .discarded h p.binding = some t ∧
    t.globalBinding = some (attach h).ctor ∧
    t.completion = .normal none ∧
    scriptEnd strict t = .normal (expected strict)

theorem ObservedIn.reading {draft p} (ok : ObservedIn draft p) (strict : Bool) :
    Reading strict p := by
  intro h invoke
  obtain ⟨hit,ctor,empty,all,_⟩ := ok.2.2 h invoke
  exact ⟨_,hit,ctor,empty,all strict⟩

end JsProof.Test262.StaticArrow

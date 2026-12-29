import Test262GlobalVisibilityTransfer

/-!
Script and non-strict eval var bindings use writable ordinary data properties. Strict eval instead updates its own declarative cell. Every accepted global iteration is paired with an ordinary Set and Get for an arbitrary getter implementation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalVisibility
open JsProof.Values JsProof.Objects
open JsProof.Objects.ForIn

abbrev Store := Heap (Option Text)

inductive Binding where
  | property (slot : Text) (configurable : Bool)
  | declarative
  deriving DecidableEq, Lean.ToExpr

def Binding.Bound (b : Binding) (i : ObjectId) (h : Store) : Prop :=
  match b with
  | .declarative => True
  | .property x config => ∃ o v, h.node i = some o ∧
      o.own (.string x) = some (.data v true true config)

def Binding.assign (b : Binding) (i : ObjectId) (k : Text) (h : Store) : Option Store :=
  match b with
  | .declarative => some {h with extra := some k}
  | .property x config => do
    let o ← h.node i
    let .data _ true true a ← o.own (.string x) | none
    if a = config then
      some (h.setNode i (o.put (.string x) (.data (.primitive (.text k)) true true a)))
    else none

def Binding.Updated (b : Binding) (i : ObjectId) (h : Store) (k : Text) (t : Store) : Prop :=
  match b with
  | .declarative => t = {h with extra := some k}
  | .property x _ => ∀ call, Set call h i (.string x) (.primitive (.text k)) (.object i) 1 (.normal true,t) ∧
      Get call t i (.string x) (.object i) 1 (.normal (.primitive (.text k)),t)

variable {b : Binding} {i : ObjectId} {h t : Store} {k : Text} {tests : List Text}

theorem Binding.update (k : Text) (ok : b.Bound i h) :
    ∃ t, b.assign i k h = some t ∧ Related h t ∧ b.Bound i t ∧ b.Updated i h k t := by
  cases b with
  | declarative =>
    exact ⟨{h with extra := some k},rfl,fun _ o seen => ⟨o,seen,.refl _⟩,True.intro,rfl⟩
  | property x conf =>
    obtain ⟨o,v,node,own⟩ := ok
    let u := o.put (.string x) (.data (.primitive (.text k)) true true conf)
    let t := h.setNode i u
    have next : t.node i = some u := Heap.node_setNode node _
    have after : u.own (.string x) = some (.data (.primitive (.text k)) true true conf) :=
      Object.own_put _ _ _
    have shape : Layout o u := Layout.replace own rfl
    refine ⟨t,?_,Related.replace node shape,⟨u,_,next,after⟩,?_⟩
    · rw [assign,node]
      dsimp only [Bind.bind,Option.bind]
      rw [own]
      dsimp only [Bind.bind,Option.bind]
      rw [ite_eq_left rfl]
    · intro call
      exact ⟨⟨_,.own node own,.data (.replace node own)⟩,⟨_,.own next after,.data⟩⟩

def passes (k : Text) : List Text → Bool
  | [] => true
  | q::qs => if k = q then false else passes k qs

theorem no_match (miss : k ∉ tests) : passes k tests = true := by
  induction tests with
  | nil => rfl
  | cons q qs ih =>
    have ne : k ≠ q := fun eq => miss (eq ▸ List.Mem.head qs)
    rw [passes,ite_eq_right ne]
    exact ih (fun m => miss (.tail q m))

def Binding.body (b : Binding) (i : ObjectId) (tests : List Text) : Body (Option Text) :=
  fun key current => do
    let next ← b.assign i key current
    if passes key tests then some next else none

def Binding.Passed (b : Binding) (i : ObjectId) (tests : List Text)
    (h : Store) (k : Text) (t : Store) := b.Updated i h k t ∧ k ∉ tests

theorem Binding.passed (k : Text) (h : Store) (allowed : k ∉ tests) (ok : b.Bound i h) :
    ∃ t, b.body i tests k h = some t ∧ Related h t ∧ b.Bound i t ∧ b.Passed i tests h k t := by
  obtain ⟨t,step,rel,init,act⟩ := update k ok
  refine ⟨t,?_,rel,init,act,allowed⟩
  rw [body,step]
  dsimp only [Bind.bind,Option.bind]
  rw [no_match allowed,ite_eq_left rfl]

def Hidden (h : Store) (i : ObjectId) (tests : List Text) :=
  ∀ k ∈ tests, ¬ Visible h (some i) k

def Loop (b : Binding) (i : ObjectId) (tests : List Text)
    (h : Store) (ks : List Text) (t : Store) :=
  Walk (b.body i tests) h (start i) ks t ∧ Related h t ∧ b.Bound i t ∧
  Sequence (b.Passed i tests) h ks t ∧ ks.Nodup ∧ ∀ k, k ∈ ks ↔ Visible h (some i) k

theorem completed (ends : Ends h (start i) fuel) (ok : b.Bound i h)
    (absent : Hidden h i tests) : ∃ ks t, Loop b i tests h ks t :=
  transfer_total ends ok (Binding.passed (tests:=tests))
    (fun k visible mem => absent k mem visible)

theorem complete_ordinary (linked : h.Linked) (acyclic : h.Acyclic) (valid : h.Valid (some i))
    (ok : b.Bound i h) (absent : Hidden h i tests) : ∃ ks t, Loop b i tests h ks t := by
  obtain ⟨ks,run,_,_⟩ := total linked acyclic valid (Nat.le_refl (budget h))
  exact completed ⟨ks,run⟩ ok absent

theorem Loop.latest (loop : Loop b i tests h ks t) (last : ks.getLast? = some k) :
    ∃ before, b.Updated i before k t ∧ k ∉ tests :=
  loop.2.2.2.1.latest last

theorem Loop.iterated (loop : Loop (.property x conf) i tests h ks t)
    (ok : Binding.Bound (.property x conf) i h) : x ∈ ks := by
  obtain ⟨_,_,node,slot⟩ := ok
  exact (loop.2.2.2.2.2 x).mpr ((own_visible node slot).mpr rfl)

end JsProof.Test262.GlobalVisibility

import Test262PrototypeChainGuard

set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeChain
open DescriptorScripts (Store)
open DescriptorView (realm)

def declared (h : Store) : Item → Store
  | .regular s => DescriptorScripts.declared h s
  | .loop x _ _ => DescriptorScripts.reserve h x

def initial (p : List Item) : Store := p.foldl declared realm

def step (strict helper : Bool) (h : Store) : Item → Option Store
  | .regular s => DescriptorScripts.step strict helper h s
  | .loop x obj bs => walk h x obj bs

def Acts (strict helper : Bool) (h : Store) (item : Item) (t : Store) : Prop :=
  match item with
  | .regular s => DescriptorScripts.Acts strict helper h s t
  | .loop x obj bs => Iterated h x obj bs t

theorem step_iff : step strict helper h item = some t ↔ Acts strict helper h item t := by
  cases item with
  | regular _ => exact DescriptorScripts.step_iff
  | loop _ _ _ => exact walk_iff

def run (strict helper : Bool) (h : Store) : List Item → Option Store
  | [] => some h
  | i :: p => do
    let t ← step strict helper h i
    run strict helper t p

inductive Sequence (strict helper : Bool) : Store → List Item → Store → Prop where
  | done : Sequence strict helper h [] h
  | more : Acts strict helper h x t → Sequence strict helper t p u →
    Sequence strict helper h (x :: p) u

theorem run_iff : run strict helper h p = some u ↔ Sequence strict helper h p u := by
  induction p generalizing h with
  | nil =>
    constructor
    · intro ok; cases ok; exact .done
    · intro done; cases done; rfl
  | cons x p ih =>
    constructor
    · intro ok
      obtain ⟨_,step,rest⟩ := Objects.Assign.bind_some_iff.mp ok
      exact .more (step_iff.mp step) (ih.mp rest)
    · intro ran
      cases ran with
      | more step rest =>
        exact Objects.Assign.bind_some_iff.mpr ⟨_,step_iff.mpr step,ih.mpr rest⟩

theorem deterministic (one : Sequence strict helper h p u)
    (two : Sequence strict helper h p v) : u = v :=
  Option.some.inj ((run_iff.mpr one).symm.trans (run_iff.mpr two))

def accepts (strict helper : Bool) (p : List Item) :=
  (run strict helper (initial p) p).isSome

def obligation (p : List Item) := p.any observes

def Completes (strict helper : Bool) (p : List Item) :=
  safe p = true ∧ obligation p = true ∧ (∀ value, Shadowed strict value) ∧
    ∃ t, Sequence strict helper (initial p) p t

theorem accepts_iff : accepts strict helper p = true ↔ (∀ value, Shadowed strict value) ∧
    ∃ t, Sequence strict helper (initial p) p t := by
  rw [accepts]
  constructor
  · intro ok
    cases found : run strict helper (initial p) p with
    | none => rw [found] at ok; cases ok
    | some t => exact ⟨shadowed strict,t,run_iff.mp found⟩
  · rintro ⟨_,t,ran⟩
    rw [run_iff.mpr ran]
    rfl

end JsProof.Test262.PrototypeChain

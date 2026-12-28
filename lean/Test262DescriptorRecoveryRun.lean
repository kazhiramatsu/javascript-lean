import Test262DescriptorRecoveryScope

set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorRecovery
open DescriptorScripts (Store)
def initial (p : List Block) : Store := p.foldl setup DescriptorScripts.fresh

def run (strict helper : Bool) (h : Store) : List Block → Option Store
  | [] => some h
  | i :: p => do
    let t ← step strict helper h i
    run strict helper t p

inductive Sequence (strict helper : Bool) : Store → List Block → Store → Prop where
  | done : Sequence strict helper h [] h
  | more : Applies strict helper h x t → Sequence strict helper t p u →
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

theorem preserved_on_failure (ok : Sequence strict helper h (.attempt actions c :: p) t) :
    ∃ prior bad tail before caught endCatch,
      actions = prior ++ (bad :: tail) ∧ Normal strict h prior before ∧
      DescriptorScripts.perform strict before bad = some (.typeError,caught) ∧
      (∃ a b, DescriptorScripts.Sequence strict helper caught c.before a ∧
        Recorded a c.record b ∧ DescriptorScripts.Sequence strict helper b c.after endCatch) ∧
      Sequence strict helper endCatch p t := by
  cases ok with
  | more first rest =>
    change Recovered _ _ _ _ _ _ at first
    obtain ⟨caught,a,b,failed,earlier,typed,later⟩ := first
    obtain ⟨prior,bad,tail,before,split,done,hit,_⟩ := failed
    exact ⟨prior,bad,tail,before,caught,_,split,done,hit,⟨a,b,earlier,typed,later⟩,rest⟩

def accepts (strict helper : Bool) (p : List Block) :=
  (run strict helper (initial p) p).isSome

def obligation (p : List Block) := p.any observes

def Completes (strict helper : Bool) (p : List Block) :=
  safe p = true ∧ obligation p = true ∧
    ∃ t, Sequence strict helper (initial p) p t

theorem accepts_iff : accepts strict helper p = true ↔
    ∃ t, Sequence strict helper (initial p) p t := by
  rw [accepts]
  constructor
  · intro ok
    cases found : run strict helper (initial p) p with
    | none => rw [found] at ok; cases ok
    | some t => exact ⟨t,run_iff.mp found⟩
  · rintro ⟨t,ran⟩
    rw [run_iff.mpr ran]
    rfl

end JsProof.Test262.DescriptorRecovery

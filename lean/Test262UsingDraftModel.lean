import Test262CompletionsFlatRead

/-!
ECMAScript 2027 draft, 23 December 2026. Synchronous using with
nullish initializers, §§7.5.2, 7.5.4, 14.2.2 and 14.3.1.2–3.
The independent edition 16 declaration grammar does not import this file.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Completions.UsingDraft
open GeneratorMeta (unpack)

structure Program where
  prior : Option Scalar
  first : Binding
  rest : List Binding
  deriving DecidableEq

def Program.items (p : Program) := p.first :: p.rest

/-- One synchronous declaration with no explicit method. Existing stack
entries are opaque. Other values are outside this fragment. -/
def register {α : Type} (stack : List α) : Option Scalar → Option (List α)
  | some .null | some .undef => some stack
  | _ => none

def prepare {α : Type} (s : State) (stack : List α) :
    List Binding → Option (State × List α)
  | [] => some (s,stack)
  | b :: bs => do
    let stack ← register stack b.initial
    let t ← bindValue .immutable s b
    prepare t stack bs

/-- DisposeResources with an empty stack leaves even an abrupt completion
untouched. Nothing in this profile can create a nonempty local stack. -/
def dispose {α : Type} (c : Completion) : List α → Option Completion
  | [] => some c
  | _ => none

def Program.eval (p : Program) : Action := fun s => do
  let ready ← reserveAll true s p.items
  let (t,entries) ← prepare ready ([] : List Unit) p.items
  let c ← dispose empty entries
  return (append ⟨.normal,p.prior⟩ c,t)

def admitted : List Binding → Prop
  | [] => True
  | b :: bs =>
    (b.initial = some .null ∨ b.initial = some .undef) ∧ admitted bs

theorem register_iff {α : Type} {before after : List α} {v} :
    register before v = some after ↔
      (v = some .null ∨ v = some .undef) ∧ after = before := by
  cases v with
  | none => simp [register]
  | some x => cases x <;> simp [register,eq_comm]

theorem unchanged {α : Type} {before after : List α} {s t : State} {bs}
    (ok : prepare s before bs = some (t,after)) :
    admitted bs ∧ after = before ∧ initializeAll .immutable s bs = some t := by
  induction bs generalizing s before with
  | nil =>
    rw [prepare] at ok
    cases ok
    exact ⟨True.intro,rfl,rfl⟩
  | cons b bs ih =>
    rw [prepare] at ok
    obtain ⟨next,add,ok⟩ := unpack ok
    obtain ⟨mid,stored,ok⟩ := unpack ok
    obtain ⟨good,untouched⟩ := register_iff.mp add
    obtain ⟨rest,equal,writes⟩ := ih ok
    refine ⟨⟨good,rest⟩,equal.trans untouched,?_⟩
    rw [initializeAll,stored]
    exact writes

theorem initialized {α : Type} (prior : List α) {s t : State} {bs}
    (allowed : admitted bs) (done : initializeAll .immutable s bs = some t) :
    prepare s prior bs = some (t,prior) := by
  induction bs generalizing s with
  | nil =>
    rw [initializeAll] at done
    cases done
    rfl
  | cons b bs ih =>
    rw [admitted] at allowed
    rw [initializeAll] at done
    obtain ⟨mid,stored,done⟩ := unpack done
    have add : register prior b.initial = some prior :=
      register_iff.mpr ⟨allowed.1,rfl⟩
    rw [prepare,add,stored]
    exact ih allowed.2 done

theorem completion {p : Program} {s c t} (ok : p.eval s = some (c,t)) :
    c = ⟨.normal,p.prior⟩ ∧ admitted p.items ∧ ∃ ready,
      reserveAll true s p.items = some ready ∧
      initializeAll .immutable ready p.items = some t ∧
      prepare ready ([] : List Unit) p.items = some (t,[]) := by
  rw [Program.eval] at ok
  obtain ⟨ready,reserve,ok⟩ := unpack ok
  obtain ⟨⟨mid,entries⟩,ran,ok⟩ := unpack ok
  obtain ⟨allowed,noneAdded,writes⟩ := unchanged ran
  subst entries
  cases ok
  exact ⟨append_empty _,allowed,ready,reserve,writes,ran⟩

theorem eval_of_initialization {p : Program} {s ready t}
    (ok : admitted p.items) (fresh : reserveAll true s p.items = some ready)
    (done : initializeAll .immutable ready p.items = some t) :
    p.eval s = some (⟨.normal,p.prior⟩,t) := by
  rw [Program.eval,fresh]
  change (prepare ready ([] : List Unit) p.items >>= _) = _
  rw [initialized _ ok done]
  exact congrArg (fun c => some (c,t)) (append_empty _)

end JsProof.Test262.Completions.UsingDraft

import Test262ConstantProbe

/-! Single-call Test262 scripts about standard constant descriptors
and the identities of selected global bindings. The selected site comes
from the target and key alone. A referenced object must resolve to the
same intrinsic and evaluate to the same value for every address map. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Constants

def Reference.Agrees (expr : Reference) (slot : Slot) : Prop :=
  ∃ name, expr.resolve = some name ∧ slot.identity = some name ∧
    ∀ ids, expr.evaluate ids = some (slot.value ids)

def agrees : Option Reference → Slot → Bool
  | none, _ => true
  | some expr, slot =>
    match expr.resolve with
    | some name => decide (slot.identity = some name)
    | none => false

theorem agrees_iff (expression : Option Reference) (slot : Slot) :
    agrees expression slot = true ↔ ∀ expr, expression = some expr → expr.Agrees slot := by
  cases expression with
  | none => exact ⟨fun _ _ eq => (by cases eq),fun _ => rfl⟩
  | some expr =>
    rw [agrees]
    cases hit : expr.resolve with
    | none =>
      refine ⟨fun bad => (by cases bad),?_⟩
      intro all
      obtain ⟨_,resolved,_⟩ := all expr rfl
      rw [hit] at resolved
      cases resolved
    | some name =>
      simp only [decide_eq_true_eq]
      constructor
      · intro same expr' eq
        cases eq
        refine ⟨_,hit,same,?_⟩
        intro ids
        rw [expr.evaluated hit,slot.reference_value same]
      · intro all
        obtain ⟨_,resolved,id,_⟩ := all expr rfl
        cases Option.some.inj (hit.symm.trans resolved)
        exact id

private def zero : Addresses := fun _ => 0

private theorem stable (base : Properties.Statement) (slot : Slot) (ids : Addresses) :
    base.expects (slot.value ids) = base.expects (slot.value zero) := by
  cases slot with
  | reference =>
    unfold Properties.Statement.expects
    cases base.value with
    | none => rfl
    | some v => cases v <;> rfl
  | _ => rfl

def Matches (s : Statement) (p : Site) : Prop :=
  s.base.writable = p.mutable ∧ s.base.enumerable = false ∧
  s.base.configurable = p.mutable ∧
  (∀ ids v, s.base.value = some v → v.value = p.slot.value ids) ∧
  (∀ expr, s.expression = some expr → expr.Agrees p.slot)

def Statement.normal (s : Statement) : Prop :=
  ∃ p, lookup s = some p ∧ Matches s p ∧ Executes s p

def Statement.check (s : Statement) : Bool :=
  match lookup s with
  | none => false
  | some p =>
    decide (s.base.writable = p.mutable) && !s.base.enumerable &&
      decide (s.base.configurable = p.mutable) && s.base.expects (p.slot.value zero) &&
      agrees s.expression p.slot

theorem Statement.check_iff (s : Statement) : s.check = true ↔ s.normal := by
  unfold Statement.check
  cases hit : lookup s with
  | none =>
    refine ⟨fun bad => (by cases bad),?_⟩
    rintro ⟨_,resolved,_⟩
    rw [hit] at resolved
    cases resolved
  | some p =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',agrees_iff]
    constructor
    · rintro ⟨⟨⟨⟨w,e⟩,c⟩,v⟩,expr⟩
      refine ⟨_,hit,⟨w,e,c,?_,expr⟩,executes s p⟩
      intro ids
      exact (s.base.expects_iff _).mp ((stable _ _ ids).trans v)
    · rintro ⟨q,yes,⟨w,e,c,v,expr⟩,_⟩
      cases Option.some.inj (hit.symm.trans yes)
      exact ⟨⟨⟨⟨w,e⟩,c⟩,(s.base.expects_iff _).mpr (v zero)⟩,expr⟩

inductive Completes : List Statement → Prop where
  | single : Statement.normal s → Completes [s]

def check : List Statement → Bool
  | [s] => s.check
  | _ => false

theorem completes_iff (ss : List Statement) : check ss = true ↔ Completes ss := by
  cases ss with
  | nil => exact ⟨fun h => (by cases h),fun h => (by cases h)⟩
  | cons s rest =>
    cases rest with
    | nil =>
      exact ⟨fun ok => .single (s.check_iff.mp ok),
        fun h => by cases h with | single done => exact s.check_iff.mpr done⟩
    | cons => exact ⟨fun h => (by cases h),fun h => (by cases h)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts ss, Lexed strict effective ts ∧ parse ts = some ss ∧ ss ≠ [] ∧ Completes ss

theorem pass {src header body : String} {ts : Values.Source.Tokens} {ss : List Statement}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : Values.Source.lexAll body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : check ss = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,ss,lexed bind comment tokens strict,parsed,nonempty,(completes_iff ss).mp ok⟩

end JsProof.Test262.Constants

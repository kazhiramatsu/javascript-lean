import Test262TemporalFactoryOptionResult

/-!
An option must have the supported policy and be accepted in the method's
read order. Each item has a separate derivation. A later block has a fresh
expectation and is evaluated only after the preceding block has completed.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFactoryOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalOverflow (Item Held Made Backed factoryOK)
open TemporalTypes (Global TypeErrorInfo)
open TemporalStringOption (Expected Clear V)
open Values (Text Number)

def Trial.policy (q : Trial) :=
  match q.field with
  | .overflow => decide (q.reply = ascii "constrain")
  | .disambiguation => decide (q.reply = ascii "compatible")
  | .offset => decide (q.reply = ascii "reject")
  | _ => false

def block (f : Family) (b : Block) :=
  let q := b.trial
  let xs := b.inputs.items
  q.policy && (q.plan f).valid f q.bag q.reply &&
    decide (0 < xs.length ∧ xs.length ≤ Arrays.maxLength) && xs.all (test f q)

def check (p : Program) :=
  (site p.family).target.admitted && block p.family p.first &&
    p.next.all (block p.family)

structure ValidTrial (f : Family) (q : Trial) : Prop where
  answer : q.policy = true
  order : CoerceOption.Valid (q.plan f) f q.bag q.reply

structure ValidBlock (f : Family) (b : Block) : Prop where
  accepted : ValidTrial f b.trial
  range : 0 < b.inputs.items.length ∧ b.inputs.items.length ≤ Arrays.maxLength
  values : b.inputs.items.all (test f b.trial) = true

structure ValidProgram (p : Program) : Prop where
  listed : (site p.family).target.Listed
  first : ValidBlock p.family p.first
  later : ∀ b, p.next = some b → ValidBlock p.family b

variable {f : Family} {b : Block} {p : Program} {q : Trial} {xs : List Item}

theorem blockValid (ok : block f b = true) : ValidBlock f b := by
  simp only [block,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨policy,order⟩,size⟩,all⟩ := ok
  exact ⟨⟨policy,CoerceOption.valid order⟩,of_decide_eq_true size,all⟩

theorem valid (ok : check p = true) : ValidProgram p := by
  obtain ⟨ready,after⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨listed,first⟩ := Bool.and_eq_true_iff.mp ready
  refine ⟨TemporalBuiltin.listed listed,blockValid first,?_⟩
  intro b present
  rw [present] at after
  exact blockValid after

theorem supported (h : xs.all (test f q) = true) : xs.all (factoryOK f) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h ⊢
    obtain ⟨_,result⟩ := checked h.1
    exact ⟨result.supported,ih h.2⟩

end JsProof.Test262.TemporalFactoryOption

import Test262TypedArrayIndexSearch
import Test262TypedArrayIndexImage

/-! Numeric property queries. The expected value is compared only after
the descriptor has been computed. The same observation is justified
for arbitrary ordinary prototype contents and getter implementations. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayIndex
open Objects
open Values (Datum Number)

inductive Access where
  | read | has | descriptor | value | writable | enumerable | configurable
  deriving Repr, Lean.ToExpr

structure Query where
  access : Access
  key : Key
  expected : Datum
  deriving Repr, Lean.ToExpr

def observed : Access → Option Descriptor → Option Objects.Value
  | .has,entry => some (.primitive (.flag entry.isSome))
  | .descriptor,none | .read,none => some .undef
  | .value,some (.data v ..) | .read,some (.data v ..) => some v
  | .writable,some (.data _ w ..) => some (.primitive (.flag w))
  | .enumerable,some d => some (.primitive (.flag d.enumerable))
  | .configurable,some d => some (.primitive (.flag d.configurable))
  | _,_ => none

def Query.check (s : Sample) (q : Query) : Bool :=
  match route q.key with
  | some (.numeric n) => decide (observed q.access (s.descriptor n) = some (.primitive q.expected))
  | _ => false

def NoLookup (a : Snapshot) (key : Key) (d : Option Descriptor) : Prop :=
  ∀ (S : Type) (h : Heap S) (fuel : Nat) (call : Calls S) (this : Objects.Value),
    inspect a h key = some d ∧ has a h key fuel = some d.isSome ∧
    ∃ v, observed .read d = some v ∧ fetch call a h key this fuel = some (.normal v,h)

theorem no_lookup (tag : Classified key (.numeric n)) (a : Snapshot) :
    NoLookup a key (a.descriptor n) := by
  intro S h fuel call this
  cases found : a.descriptor n with
  | none =>
    obtain ⟨own,no,read⟩ := missing tag found h fuel
    exact ⟨own,no,.undef,rfl,read call this⟩
  | some d =>
    obtain ⟨i,valid,rfl⟩ := descriptor_iff.mp found
    obtain ⟨own,ok,read⟩ := present tag valid h fuel
    exact ⟨own,ok,_,rfl,read call this⟩

def Answers (a : Snapshot) (q : Query) : Prop :=
  ∃ n, Classified q.key (.numeric n) ∧
    observed q.access (a.descriptor n) = some (.primitive q.expected) ∧
    NoLookup a q.key (a.descriptor n)

variable {s : Sample} {k : TypedArrays.Element} {f : TypedArrayFamily.Factory}
    {little : Bool} {mem : DataViews.Bytes} {q : Query}

theorem answers_iff (ok : Prepared s k f little mem) :
    q.check s = true ↔ Answers (s.snapshot k f little mem) q := by
  rw [Query.check]
  constructor
  · intro good
    cases entry : route q.key with
    | none => rw [entry] at good;cases good
    | some kind =>
      rw [entry] at good
      cases kind with
      | ordinary => cases good
      | numeric n =>
        have tag := classified_iff.mp entry
        refine ⟨n,tag,?_,no_lookup tag _⟩
        rw [← ok.matches]
        exact of_decide_eq_true good
  · rintro ⟨n,classed,seen,_⟩
    rw [classed.run]
    dsimp only
    rw [decide_eq_true_eq,ok.matches,seen]

end JsProof.Test262.TypedArrayIndex

import FlowAnnexLocalScript
import FlowAnnexParameterSample
import Test262AnnexLocalContrast

/-!
The two contrasts vary one publication rule at a time. A nested
block becomes visible if the intervening binding is ignored. For
duplicate declarations, an extra alias changes the descriptor even
when a switch evaluates no case. The diagnostic records the value
supplied by the actual copy in a block.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option maxRecDepth 18000
namespace JsProof.Test262.AnnexLocalComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal Block)
open GeneratorMeta (num key str ascii)
open LexicalInit (Store reserve initialized)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {v r q : V} {strict flag selection : Bool} {a b n i : Nat}


open AnnexEvalComposition (globals declare)
open AnnexLocal.Contrast (Observation expected)

def differs (a b : Nat) :=
  Trace (nested false a b) {} [num a] (innerState a b) ∧
  Trace (nested true a b) {} [num b] (copied (outerState a) b) ∧
  Properties.same (num a) (num a) = true ∧ Properties.same (num b) (num a) = false

theorem differs_iff : differs a b ↔ AnnexLocal.Contrast.differs a b := by
  rw [differs,AnnexLocal.Contrast.differs,Trace,Trace,trace_iff,trace_iff,nested_eq,
    overwrite_eq,AnnexLocal.nest,AnnexLocal.Contrast.writes_twice]
  exact ⟨fun h => ⟨rfl,rfl,h.2.2⟩,fun h => ⟨rfl,rfl,h.2.2⟩⟩

def inspect (v : V) : Code State Observation :=
  .read fun t => .done ⟨t.globals.own (key "a"),v⟩

def standard (selection : Bool) : Code State Observation :=
  (doubleBlock selection).bind fun _ => inspect .undef

def copy (inner : Store) : Code State V :=
  (isolate inner (load 0)).bind fun slot =>
    (AnnexParameterComposition.capture "a" slot.1).bind fun _ => .done slot.1

def extra (selection : Bool) : Code State Observation :=
  (globals.lift id (declare (key "a") false)).bind fun _ =>
    (declareBoth selection).bind fun inner =>
      if selection then inspect .undef
      else (copy inner).bind fun _ => (copy inner).bind inspect

theorem standard_eq (selection : Bool) :
    (effect (standard selection) {}).map Prod.fst = AnnexLocal.Contrast.standard selection := by
  rw [standard,sequence,store_effect,double_eq,AnnexLocal.Contrast.standard]
  cases AnnexLocal.doubleBlock selection {} <;> rfl

theorem extra_eq (selection : Bool) :
    (effect (extra selection) {}).map Prod.fst = AnnexLocal.Contrast.extra selection := by
  cases selection <;> rfl

def observed (op : Code State Observation) (result : Observation) :=
  ∃ t, Trace op {} result t

theorem observed_result {op : Code State Observation} {value : Observation} :
    observed op value ↔ (effect op {}).map Prod.fst = some value := by
  constructor
  · rintro ⟨t,ran⟩
    rw [trace_iff.mp ran];rfl
  · intro eq
    cases h : effect op {} with
    | none => rw [h] at eq;cases eq
    | some pair =>
      obtain ⟨a,t⟩ := pair
      rw [h] at eq
      cases eq
      exact ⟨t,trace_iff.mpr h⟩

def splitAlias (selection : Bool) :=
  observed (standard selection) ⟨none,.undef⟩ ∧
    observed (extra selection) ⟨some (.data (expected selection) true true false),expected selection⟩ ∧
    (effect (standard selection) {}).map Prod.fst ≠ (effect (extra selection) {}).map Prod.fst

theorem split_iff :
    splitAlias selection ↔
    AnnexLocal.Contrast.standard selection = some ⟨none,.undef⟩ ∧
    AnnexLocal.Contrast.extra selection =
      some ⟨some (.data (expected selection) true true false),expected selection⟩ ∧
    AnnexLocal.Contrast.standard selection ≠ AnnexLocal.Contrast.extra selection := by
  rw [splitAlias,observed_result,observed_result,standard_eq,extra_eq]

theorem separate (selection : Bool) : splitAlias selection :=
  split_iff.mpr (AnnexLocal.Contrast.distinct selection)

end JsProof.Test262.AnnexLocalComposition

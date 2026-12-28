import Test262JumpLetSimple
import Test262JumpLetNested

/-!
A closed formula supplies the count but is checked against the operational trace and SameValue. Zero iterations still perform exactly one test. The trace also gives the exact minimum outer fuel, independent of inner-loop execution costs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpLet
open GeneratorMeta (V)
open Values (Number)

inductive Body where
  | one (op : Simple)
  | two (op : Nested)
  deriving Lean.ToExpr

def Body.width : Body → Nat
  | .one _ => 1
  | .two _ => 2

def Body.labels : Body → List String
  | .one op => op.labels
  | .two op => op.labels

def Body.action : Body → Action
  | .one op => op.action
  | .two op => op.action

theorem advances (body : Body) : Progress body.width body.labels body.action := by
  cases body with
  | one op => exact simple op
  | two op => exact nested op

structure Program where
  limit : Nat
  body : Body
  expected : Nat
  message : Values.Text
  deriving Lean.ToExpr

def output (p : Program) := advance p.body.width p.limit (initial 0)
def loop (p : Program) := machine p.limit p.body.labels p.body.action

theorem final_state (p : Program) :
    (output p).index = p.limit ∧ (output p).total = p.limit*p.body.width ∧
    (output p).history.locals.length = p.limit+1 ∧
    (output p).cell.leave = some .referenceError := by
  obtain ⟨i,t,h⟩ := counts p.body.width p.limit (initial 0)
  rw [show (initial 0).index = 0 from rfl,Nat.zero_add] at i
  rw [show (initial 0).total = 0 from rfl,Nat.zero_add] at t
  rw [(starts 0).2.1,Nat.add_comm 1] at h
  exact ⟨i,t,h,rfl⟩

def Safe (p : Program) : Prop :=
  p.limit ≤ 2^53 ∧ p.limit*p.body.width ≤ 2^53 ∧ p.expected ≤ 2^53

def certificate (p : Program) : Prop :=
  ∃ (v : V), TryLoop.Trace (loop p) (p.limit+1) true .undef (initial 0)
    (.normal (some v),output p) ∧
    ∀ fuel, (loop p).run fuel true .undef (initial 0) =
      if p.limit+1 ≤ fuel then some (.normal (some v),output p) else none

theorem full {p} (ok : Safe p) : certificate p := by
  obtain ⟨v,t⟩ := progress_trace (advances p.body) ok.1 p.limit (initial 0)
    (Nat.zero_add _) .undef
  exact ⟨v,t,t.exact⟩

def compare (p : Program) (s : Frame) :=
  Harness.same (.number (.ofNat s.total)) (.number (.ofNat p.expected))

def check (p : Program) : Bool :=
  decide (p.limit ≤ 2^53) && (decide (p.limit*p.body.width ≤ 2^53) &&
    (decide (p.expected ≤ 2^53) && decide (p.limit*p.body.width = p.expected)))

def Observed (p : Program) : Prop :=
  Safe p ∧ certificate p ∧ compare p (output p) = true ∧
    ∀ i, i < p.limit →
      let current := advance p.body.width i (initial 0)
      ExactIncrement current.index ∧ ∀ j, j < p.body.width → ExactIncrement (current.total+j)

theorem agrees {p : Program} (ok : Safe p) :
    compare p (output p) = true ↔ p.limit*p.body.width = p.expected := by
  rw [compare,Harness.same_iff,(final_state p).2.1]
  exact ⟨fun h => Number.natural_injective ok.2.1 ok.2.2 (Values.Datum.number.inj h),
    fun h => by rw [h]⟩

theorem check_iff {p} : check p = true ↔ Observed p := by
  unfold check
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,c,eq⟩
    have ok : Safe p := ⟨a,b,c⟩
    exact ⟨ok,full ok,(agrees ok).mpr eq,fun _ => exact_prefix a b⟩
  · rintro ⟨ok,_,checked,_⟩
    exact ⟨ok.1,ok.2.1,ok.2.2,(agrees ok).mp checked⟩

theorem wrong_count {p} (ok : Safe p) (bad : p.limit*p.body.width ≠ p.expected) :
    certificate p ∧ compare p (output p) ≠ true :=
  ⟨full ok,fun hit => bad ((agrees ok).mp hit)⟩

end JsProof.Test262.JumpLet

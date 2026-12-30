import Test262SmTypedCoerceEffects

/-!
Two nested finite traces preserve separate loop and activation counters. Derive the exact number of calls to valueOf from arbitrary executions. Require positive loops before recovering the tested comparison from the final visit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedCoerce
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)


open Values (Number)
open SmClassMembers (same endCheck)
open SmStrictRebind (less)
open SmTargetCall (Rounds)
open TypedArrayWrite (Layout State)

def Method.calls : Method → Nat
  | .define _ => 0
  | .plain | .reflect _ => 1

def Method.comparison : Method → Bool
  | .plain => true
  | .reflect b => b
  | .define b => !b

def Action (m : Method) (n i : Nat) (le : Bool) : Prop :=
  match m with
  | .plain => Applied n i le
  | .reflect b => Applied n i le ∧ flag true = flag b
  | .define b => Declined i le ∧ flag false = flag b

theorem assertion {m n i le} (ok : Action m n i le) : m.comparison = true := by
  cases m with
  | plain => rfl
  | reflect b | define b =>
    have same := ok.2
    cases b <;> first | rfl | cases same

def Event (r : Row) (le : Bool) := fun i (s t : Nat) =>
  s = i * r.method.calls ∧ t = s + r.method.calls ∧ Action r.method r.size s le

theorem moved {r : Row} (within : r.size ≤ Arrays.maxLength)
    (right : r.method.comparison = true) {i} (live : i < r.size) (le : Bool) :
    Event r le i (i * r.method.calls) ((i+1) * r.method.calls) := by
  refine ⟨rfl,Nat.succ_mul _ _,?_⟩
  have ready := applied live (Nat.le_trans within (by decide : Arrays.maxLength ≤ 2^53)) le
  cases direction : r.method with
  | plain => rw [Method.calls,Nat.mul_one];exact ready
  | reflect b =>
    rw [direction] at right
    rw [Method.calls,Nat.mul_one]
    cases b with
    | true => exact ⟨ready,rfl⟩
    | false => cases right
  | define b =>
    rw [direction] at right
    cases b with
    | false => exact ⟨declined _ _,rfl⟩
    | true => cases right

def Row.expected (r : Row) := r.claim.getD r.size
def Row.hits (r : Row) := r.size * r.method.calls
def Row.bounds (r : Row) :=
  0 < r.size ∧ r.size ≤ Arrays.maxLength ∧ 0 < r.repeats ∧ r.repeats ≤ Arrays.maxLength ∧
    r.expected ≤ 2^53

def Row.good (r : Row) :=
  decide (0 < r.size ∧ r.size ≤ Arrays.maxLength ∧ 0 < r.repeats ∧
    r.repeats ≤ Arrays.maxLength ∧ r.expected ≤ 2^53) &&
  r.method.comparison && HarnessSelf.equal (num r.hits) (num r.expected)

structure Visit (r : Row) (le : Bool) (hits : Nat) : Prop where
  created : TypedArraySetup.Built req .int32 .passthrough
  body : Rounds r.size (Event r le) 0 r.size 0 hits
  final : num hits = num r.expected

theorem Visit.count {r le hits} (ok : Visit r le hits) : hits = r.hits := by
  have seen := ok.body.linear (fun i => i) r.method.calls (fun _ _ _ row => row.2.1)
  exact seen.trans (Nat.zero_add _)

def Invoke (r : Row) (le : Bool) := fun (_ : Nat) (s t : Nat) =>
  ∃ hits, Visit r le hits ∧ t = s + hits

structure Invocations (r : Row) (le : Bool) (total : Nat) : Prop where
  bounds : r.bounds
  calls : Rounds r.repeats (Invoke r le) 0 r.repeats 0 total

theorem Invocations.total {r le n} (ok : Invocations r le n) :
    n = r.repeats * (r.size * r.method.calls) := by
  have seen := ok.calls.linear (fun i => i) r.hits (by
    rintro _ _ _ ⟨_,step,done⟩
    rw [step.count] at done
    exact done)
  exact seen.trans (Nat.zero_add _)

theorem invocation_iff {r : Row} {le : Bool} : r.good = true ↔ ∃ k, Invocations r le k := by
  rw [Row.good,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,HarnessSelf.same_iff]
  constructor
  · rintro ⟨⟨bounds,checks⟩,same⟩
    have visit : Visit r le r.hits := by
      refine ⟨(empty 0 le).1,?_,same⟩
      have each := SmMethodLiteral.Generated.rounds (f:=Event r le)
        (fun i => i * r.method.calls) r.size bounds.2.1 (fun _ live => moved bounds.2.1 checks live le)
      rw [Nat.zero_mul] at each
      exact each
    have all := SmMethodLiteral.Generated.rounds (f:=Invoke r le)
      (fun i => i * r.hits) r.repeats bounds.2.2.2.1
      (fun i _ => ⟨r.hits,visit,Nat.succ_mul i _⟩)
    rw [Nat.zero_mul] at all
    exact ⟨_,bounds,all⟩
  · rintro ⟨_,ok⟩
    obtain ⟨_,_,_,n,visit,_⟩ := ok.calls.last ok.bounds.2.2.1
    obtain ⟨_,_,_,hit⟩ := visit.body.last ok.bounds.1
    exact ⟨⟨ok.bounds,assertion hit.2.2⟩,(congrArg num visit.count.symm).trans visit.final⟩

end JsProof.Test262.SmTypedCoerce

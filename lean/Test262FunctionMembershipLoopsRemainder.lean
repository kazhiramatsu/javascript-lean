import Test262FunctionMembershipLoopsPhases

/-! Comparison of the two numeric loop constants uses exact Number equality. The object changes occur before the instanceof test on their respective iterations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembershipLoops
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)
open FunctionMembership (callable localFn overrideFn method own fn plainObj Defined installed)
open Values (Number)

def same (i bound : Nat) := (Number.ofNat i).strictEqual (.ofNat bound) = true

theorem same_iff {i bound : Nat} (a : i ≤ 2^53) (b : bound ≤ 2^53) :
    same i bound ↔ i = bound := by
  have yes := Number.strict_int_iff (a:=Int.ofNat i) (b:=Int.ofNat bound) a b
  exact yes.trans ⟨fun e => Int.ofNat.inj e,congrArg _⟩

inductive Shift (a b i : Nat) : Store → Store → Prop where
  | steady {h} : i ≠ a → i ≠ b → Shift a b i h h
  | add : i = a → i ≠ b → Defined linked 10 true overrideFn hooked → Shift a b i linked hooked
  | restore : i ≠ a → i = b → Prototypes.Change.Applied 0 .object hooked (.object 19)
      (.object 1) (.normal (.object 19),reset) → Shift a b i hooked reset

def Body (a b i : Nat) (s t : State) :=
  (same i a ↔ i = a) ∧ (same i b ↔ i = b) ∧
  ∃ h v, Shift a b i s.heap h ∧ OutcomeAt h v ∧ Tick h v s t

def history (a b i : Nat) : State :=
  if i ≤ a then ⟨linked,0,i⟩ else
  if i ≤ b then ⟨hooked,i-a,a⟩ else
  ⟨reset,b-a,a+(i-b)⟩

theorem exit_no {a b i : Nat} (ab : a ≤ b) (bi : b ≤ i) : a + (i-b) ≤ i := by
  have le := Nat.add_le_add_right ab (i-b)
  rw [Nat.add_sub_of_le bi] at le
  exact le

end JsProof.Test262.FunctionMembershipLoops

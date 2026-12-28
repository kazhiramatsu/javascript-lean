import Test262ClassicForBranch

/-!
Connect the operational execution to the strict Test262 assertion
contract and prove the shape of the final state. The one-step evaluator
is complete for this fragment because every finite trace costs one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicFor
open ForOf (Exit Fault Scalar)
open JsProof.Objects.Properties (truthy)
open JsProof.Values (Datum Text Number)
open JsProof.Objects (Object Heap)
open GeneratorMeta (ascii)

def assertion (b : Block) (s : Frame) :=
  match b with
  | .breakOnEntry => Harness.accepts none (.flag s.flag) .undef
  | .counter n => Harness.accepts (some true) (.number (.ofNat s.count)) (.number (.ofNat n))

def Returns (b : Block) (s : Frame) :=
  match b with
  | .breakOnEntry => Harness.Returns none (.flag s.flag) .undef
  | .counter n => Harness.Returns (some true) (.number (.ofNat s.count)) (.number (.ofNat n))

theorem returns_iff {b s} : assertion b s = true ↔ Returns b s := by
  cases b <;> rw [assertion,Returns,Harness.accepts_iff]

def evaluate (p : Program) : Option (Final Frame) := do
  let (v,h) ← create p.input
  run (machine p.block) [] 1 (before v h)

def check (p : Program) : Bool :=
  (evaluate p).any fun r => assertion p.block r.state

/-- There is no fuel or one-iteration assumption in the semantic goal. -/
def Observed (p : Program) : Prop :=
  ∃ v h n r, Created p.input v h ∧ Execution (machine p.block) [] n (before v h) r ∧
    Returns p.block r.state

theorem check_iff {p} : check p = true ↔ Observed p := by
  constructor
  · intro ok
    unfold check evaluate at ok
    cases made : create p.input with
    | none => rw [made] at ok; cases ok
    | some pair =>
      obtain ⟨v,h⟩ := pair
      rw [made] at ok
      change (run (machine p.block) [] 1 (before v h)).any _ = true at ok
      cases ran : run (machine p.block) [] 1 (before v h) with
      | none => rw [ran] at ok; cases ok
      | some r =>
        rw [ran] at ok
        obtain ⟨n,_,exec⟩ := run_iff.mp ran
        exact ⟨v,h,n,r,create_iff.mp made,exec,returns_iff.mp ok⟩
  · rintro ⟨v,h,n,r,c,x,a⟩
    have one := (exact_one x).1
    have ran := (x.exact 1).1.mpr (Nat.le_of_eq one)
    unfold check evaluate
    rw [create_iff.mpr c]
    change (run (machine p.block) [] 1 (before v h)).any _ = true
    rw [ran]
    exact returns_iff.mpr a

def Post (b : Block) (r : Final Frame) : Prop :=
  match b with
  | .breakOnEntry =>
    r.phase = .body ∧ r.exit.finish = .normal (some (.bool true)) ∧ r.state.flag = true
  | .counter _ =>
    r.phase = .test ∧ r.exit.finish = .normal (some .undef) ∧ r.state.count = 0

theorem post {p} (ok : Observed p) :
    ∃ v h r, Created p.input v h ∧ truthy v = p.input.condition ∧
      Execution (machine p.block) [] 1 (before v h) r ∧
      r.state.i = some 0 ∧ r.state.heap = h ∧ r.state.operand = v ∧
      Post p.block r ∧ Returns p.block r.state := by
  obtain ⟨v,h,n,r,c,x,a⟩ := ok
  obtain ⟨rfl,eq⟩ := exact_one x
  refine ⟨v,h,r,c,c.truth,x,?_⟩
  cases kind : p.block with
  | breakOnEntry =>
    rw [kind] at a
    cases t : truthy v with
    | false =>
      rw [t] at eq
      have bad : r = quiet v h := eq
      subst r
      have fail := returns_iff.mpr a
      cases fail
    | true =>
      rw [t] at eq
      have hitEq : r = hit v h := eq
      subst r
      exact ⟨rfl,rfl,rfl,⟨rfl,rfl,rfl⟩,a⟩
  | counter n =>
    rw [kind] at x a
    cases t : truthy v with
    | false =>
      rw [t] at eq
      have noEq : r = quiet v h := eq
      subst r
      exact ⟨rfl,rfl,rfl,⟨rfl,rfl,rfl⟩,a⟩
    | true => exact False.elim (no_limit n t x)

end JsProof.Test262.ClassicFor

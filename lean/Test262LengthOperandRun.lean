import Test262LengthOperandCollect

set_option backward.match.sparseCases false
namespace JsProof.Test262.LengthOperand
open Objects
open KeyOperand (V World)
open Values (Number)

inductive Expect where
  | normal | typeError | rangeError
  deriving Repr, Lean.ToExpr

inductive Test where
  | length (n : Nat)
  | flag (x : String) (b : Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  arrayName : String
  setup : List Setup
  many : Bool
  attr : Attr
  expectation : Expect
  assertions : List Test
  deriving Repr, Lean.ToExpr

def start (p : Program) : Option (ObjectId × World) := do
  let h ← p.setup.foldlM prepareOne initial
  arguments h p.many p.attr

abbrev Answer := Objects.Completion Bool

def agrees (h : World) : Expect → Answer → Bool
  | .normal,.normal true => true
  | .typeError,.normal false | .typeError,.typeError => true
  | .rangeError,.throwValue (.object i) =>
    decide (h.node i = some { prototype := some rangeProto })
  | _,_ => false

def Expected (h : World) : Expect → Answer → Prop
  | .normal,r => r = .normal true
  | .typeError,r => r = .normal false ∨ r = .typeError
  | .rangeError,r => ∃ i, r = .throwValue (.object i) ∧ h.node i = some { prototype := some rangeProto }

def test (h : World) : Test → Bool
  | .flag x b => decide (h.extra.flags.lookup x = some b)
  | .length n => decide (KeyOperand.lookup h target Assign.lengthKey =
      some (.primitive (.number (.ofNat n))))

def Holds (h : World) : Test → Prop
  | .flag x b => h.extra.flags.lookup x = some b
  | .length n => KeyOperand.lookup h target Assign.lengthKey = some (.primitive (.number (.ofNat n)))

def checks (h : World) : List Test → Bool
  | [] => true
  | t::ts => test h t && checks h ts

def check (p : Program) : Bool := Id.run do
  let some (src,h) := start p | return false
  let some (r,t) := resize h src p.many | return false
  return agrees t p.expectation r && checks t p.assertions

def Verified (p : Program) : Prop :=
  ∃ src h r t, start p = some (src,h) ∧ Resized h src p.many (r,t) ∧
    Expected t p.expectation r ∧ ∀ a ∈ p.assertions, Holds t a

theorem completion {h e r} (ok : agrees h e r = true) : Expected h e r := by
  cases e with
  | normal =>
    cases r with
    | normal b => cases b <;> cases ok;rfl
    | _ => cases ok
  | typeError =>
    cases r with
    | normal b => cases b <;> cases ok;exact .inl rfl
    | typeError => exact .inr rfl
    | throwValue => cases ok
  | rangeError =>
    cases r with
    | throwValue v =>
      cases v with
      | object i => exact ⟨i,rfl,of_decide_eq_true ok⟩
      | _ => cases ok
    | _ => cases ok

theorem tested {h xs} (ok : checks h xs = true) : ∀ t ∈ xs, Holds h t := by
  induction xs with
  | nil => intro t mem;cases mem
  | cons x xs ih =>
    obtain ⟨yes,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro t mem
    cases mem with
    | head => cases x <;> rw [Holds] <;> exact of_decide_eq_true yes
    | tail _ mem => exact ih tail t mem

theorem verified {p} (yes : check p = true) : Verified p := by
  unfold check at yes
  cases begun : start p with
  | none => rw [begun] at yes;cases yes
  | some args =>
    obtain ⟨i,h⟩ := args
    rw [begun] at yes
    dsimp only at yes
    cases ran : resize h i p.many with
    | none => rw [ran] at yes;cases yes
    | some out =>
      obtain ⟨r,t⟩ := out
      rw [ran] at yes
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
      exact ⟨i,h,r,t,begun,resize_iff.mp ran,completion a,tested b⟩

end JsProof.Test262.LengthOperand

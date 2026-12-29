import Test262JSONRawBrandValue

/-! Thread fresh ordinary and raw allocations. Matching the helper's
boolean proves both the observed result and which syntax created
a branded object. No user property can affect that test. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONRawBrand
open Objects.JSONRaw (State Coherent isRaw)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

structure Assertion where
  expr : Expr
  expect : Bool
  deriving Repr, Lean.ToExpr

abbrev Program := List Assertion

def step (s : State) (a : Assertion) : Option State := do
  let (v,t) ← evaluate s a.expr
  guard (decide (isRaw t v = a.expect))
  return t

def Step (s : State) (a : Assertion) (t : State) :=
  ∃ v, Computed s a.expr v t ∧ isRaw t v = a.expect ∧ branded a.expr = a.expect ∧ Coherent t

theorem stepped {s a t} (valid : Coherent s) (ok : step s a = some t) : Step s a t := by
  unfold step at ok
  obtain ⟨⟨v,u⟩,read,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,result,last⟩ := bind_some_iff.mp ok
  cases last
  have done := computed read
  have got := of_decide_eq_true (acceptedGuard result)
  obtain ⟨same,coherent⟩ := exact_brand valid done
  exact ⟨v,done,got,same.symm.trans got,coherent⟩

def run (s : State) : Program → Option State
  | [] => some s
  | a::rest => do run (← step s a) rest

inductive Sequence : State → Program → State → Prop where
  | nil : Coherent s → Sequence s [] s
  | cons : Step s a t → Sequence t tail u → Sequence s (a::tail) u

theorem sequence {p s t} (valid : Coherent s) (ok : run s p = some t) : Sequence s p t := by
  induction p generalizing s with
  | nil => cases ok;exact .nil valid
  | cons a as ih =>
    rw [run] at ok
    obtain ⟨u,first,rest⟩ := bind_some_iff.mp ok
    have seen := stepped valid first
    obtain ⟨_,_,_,_,coherent⟩ := seen
    exact .cons (stepped valid first) (ih coherent rest)

theorem observes {p s t} (ok : Sequence s p t) :
    ∀ a ∈ p, branded a.expr = a.expect := by
  induction ok with
  | nil => intro _ bad; cases bad
  | cons step _ ih =>
    intro a atStep
    cases atStep with
    | head => obtain ⟨_,_,_,same,_⟩ := step;exact same
    | tail _ known => exact ih a known

def check (p : Program) := (run JSONRaw.initial p).isSome
def Verified (p : Program) := ∃ t, Sequence JSONRaw.initial p t

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases r : run JSONRaw.initial p with
  | none => rw [r] at ok; cases ok
  | some t => exact ⟨t,sequence (Objects.JSONRaw.empty _) r⟩

end JsProof.Test262.JSONRawBrand

import Test262EqualityEvalSite

/-!
The executable answer for the two nullish primitives agrees with BinaryScript.applyValues on every arithmetic state, including for != and !==. The history invariant counts dynamic calls even when they appear in different operands. Every successful Script contains exactly one direct eval and exposes the mode-dependent post-state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EqualityEval
open Values (Text)
open GeneratorMeta (V key ascii num str flag unpack repack)
open EvalPreflight (State Body engine Destination)
open EqualityIdentity (Operator)
open AnnexProperty (allowed permit)

def Nullish (v : V) := v = .undef ∨ v = .primitive .null

def Term.count : Term → Nat
  | .direct => 1
  | _ => 0

theorem Evaluated.nullish (ok : Evaluated mode s term (v,t)) :
    Nullish v ∧ s.toNat + term.count = t.toNat := by
  cases ok with
  | undef | discard => exact ⟨.inl rfl,rfl⟩
  | null => exact ⟨.inr rfl,rfl⟩
  | direct before _ _ => cases before; exact ⟨.inl rfl,rfl⟩

def answer (op : Operator) (a b : V) :=
  (if op.strict then ObjectBox.strict a b else true) != op.negative

def Compared (op : Operator) (a b : V) (want : Bool) :=
  ∀ h, BinaryScript.applyValues (.equal op.strict op.negative) a b h = some (.ok (flag want),h)

theorem justified (op : Operator) (x : Nullish a) (y : Nullish b) :
    Compared op a b (answer op a b) := by
  obtain ⟨strict,negative⟩ := op
  intro h
  cases strict <;> rcases x with rfl|rfl <;> rcases y with rfl|rfl <;> rfl

theorem Compared.unique (left : Compared op a b want) (right : Compared op a b other) :
    want = other := by
  have eq := (left BinaryScript.initial).symm.trans (right BinaryScript.initial)
  cases eq; rfl

structure Condition where
  left : Term
  op : Operator
  right : Term
  expected : Bool
  deriving Lean.ToExpr

def step (s : Bool) (c : Condition) : Option Bool := do
  let (left,t) ← eval s c.left
  let (right,u) ← eval t c.right
  guard (answer c.op left right = c.expected)
  pure u

def Step (mode s : Bool) (c : Condition) (u : Bool) :=
  ∃ a t b, Evaluated mode s c.left (a,t) ∧ Evaluated mode t c.right (b,u) ∧
    Compared c.op a b c.expected

theorem step_iff : step s c = some u ↔ Step mode s c u := by
  constructor
  · intro ok
    obtain ⟨⟨a,t⟩,left,rest⟩ := unpack ok
    obtain ⟨⟨b,w⟩,right,rest⟩ := unpack rest
    obtain ⟨_,yes,done⟩ := unpack rest
    cases done
    have l := (eval_iff (mode:=mode)).mp left
    have r := (eval_iff (mode:=mode)).mp right
    exact ⟨a,t,b,l,r,(allowed yes) ▸ justified c.op l.nullish.1 r.nullish.1⟩
  · rintro ⟨a,t,b,l,r,compared⟩
    have eq := (justified c.op l.nullish.1 r.nullish.1).unique compared
    exact repack (eval_iff.mpr l) (repack (eval_iff.mpr r) (repack (permit eq) rfl))

abbrev Program := List Condition

def count : Program → Nat
  | [] => 0
  | c::cs => c.left.count + c.right.count + count cs

def drive (s : Bool) : Program → Option Bool
  | [] => some s
  | c::cs => do drive (← step s c) cs

inductive Steps (mode : Bool) : Bool → Program → Bool → Prop
  | nil : Steps mode s [] s
  | cons : Step mode s c t → Steps mode t cs u → Steps mode s (c::cs) u

theorem drive_iff : drive s p = some t ↔ Steps mode s p t := by
  constructor
  · intro ok
    induction p generalizing s with
    | nil => cases ok; exact .nil
    | cons c cs ih =>
      obtain ⟨_,first,tail⟩ := unpack ok
      exact .cons (step_iff.mp first) (ih tail)
  · intro steps
    induction steps with
    | nil => rfl
    | cons first _ ih => exact repack (step_iff.mpr first) ih

theorem Steps.counted (ok : Steps mode s p t) : s.toNat + count p = t.toNat := by
  induction ok with
  | nil => rfl
  | cons first _ ih =>
    obtain ⟨_,_,_,left,right,_⟩ := first
    rw [count,← Nat.add_assoc,← Nat.add_assoc,left.nullish.2,right.nullish.2,ih]

def run (mode : Bool) (p : Program) : Option State := do
  let .true ← drive false p | none
  pure (finalState mode)

def Runs (mode : Bool) (p : Program) (last : State) :=
  Steps mode false p true ∧ last = finalState mode

theorem run_iff : run mode p = some last ↔ Runs mode p last := by
  constructor
  · intro ok
    obtain ⟨seen,steps,done⟩ := unpack ok
    cases seen with
    | false => cases done
    | true => cases done; exact ⟨drive_iff.mp steps,rfl⟩
  · rintro ⟨steps,rfl⟩;exact repack (drive_iff.mpr steps) rfl

theorem Runs.once (ok : Runs mode p last) :
    count p = 1 ∧ Performed mode initial last := by
  have cnt := ok.1.counted
  rw [Bool.toNat_false,Nat.zero_add] at cnt
  rw [ok.2]
  exact ⟨cnt,eval_call mode⟩

theorem Runs.global (ok : Runs false p last) :
    last.globalObj.own (key "x") = some (.data .undef true true true) :=
  (sloppy_effect ok.once.2).1

theorem Runs.hidden (ok : Runs true p last) :
    last.globalObj.own (key "x") = none :=
  (strict_effect ok.once.2).2.1

end JsProof.Test262.EqualityEval

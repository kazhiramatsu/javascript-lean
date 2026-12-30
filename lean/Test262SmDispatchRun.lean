import Test262SmDispatchResume

/-!
The checks distinguish TypeError from the original thrown number. Rebinding the saved method is scoped to the current outer generator. Reusing an older bound function after creating a new pair is outside the accepted executions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmDispatch
open Objects YieldDelegate
open GeneratorMeta (flag)

inductive Expect where
  | raised (n : Nat)
  | protocol
  | value (n : Nat)
  | result (n : Option Nat) (finished : Bool)
  deriving Lean.ToExpr

def expected : Option Nat → V
  | none => .undef
  | some n => natural n

def matchesResult : Expect → Outcome → Bool
  | .raised n,.error (.user v) => HarnessSelf.equal v (natural n)
  | .protocol,.error (.typeError .missingThrow) => true
  | .value n,.result v _ => HarnessSelf.equal v (natural n)
  | .result n b,.result v done => HarnessSelf.equal v (expected n) && HarnessSelf.equal done (flag b)
  | _,_ => false

inductive Checks : Expect → Outcome → Prop where
  | raised : Checks (.raised n) (.error (.user (natural n)))
  | protocol : Checks .protocol (.error (.typeError .missingThrow))
  | value : Checks (.value n) (.result (natural n) d)
  | result : Checks (.result n b) (.result (expected n) (flag b))

theorem comparison_iff {want got} : matchesResult want got = true ↔ Checks want got := by
  constructor
  · intro ok
    cases got with
    | result v done =>
      cases want with
      | raised | protocol => cases ok
      | value n =>
        cases (HarnessSelf.same_iff _ _).mp ok
        exact .value
      | result n b =>
        obtain ⟨eq,bit⟩ := Bool.and_eq_true_iff.mp ok
        cases (HarnessSelf.same_iff _ _).mp eq
        cases (HarnessSelf.same_iff _ _).mp bit
        exact .result
    | error e =>
      cases e with
      | user v =>
        cases want with
        | raised n =>
          cases (HarnessSelf.same_iff _ _).mp ok
          exact .raised
        | value | result | protocol => cases ok
      | referenceError => cases want <;> cases ok
      | typeError whereAt =>
        cases want with
        | protocol =>
          cases whereAt with
          | missingThrow => exact .protocol
          | _ => cases ok
        | _ => cases ok
  · intro rule
    cases rule with
    | raised | value => rw [matchesResult,HarnessSelf.same_iff]
    | protocol => rfl
    | result =>
      rw [matchesResult,Bool.and_eq_true_iff,HarnessSelf.same_iff,HarnessSelf.same_iff]
      exact ⟨rfl,rfl⟩

inductive Instruction where
  | create (guarded : Bool) (first : Nat)
  | patchNext (v : Nat)
  | own
  | replace (slot : Slot)
  | bind (sent : Nat)
  | observe (cmd : Action) (check : Expect)
  deriving Lean.ToExpr

abbrev Program := List Instruction

def fresh (s : State) (guarded : Bool) (v : Nat) : State :=
  {inner := {guarded,initial := v,prototype := s.inner.prototype}}

def step (s : State) : Instruction → Option State
  | .create guarded v => some (fresh s guarded v)
  | .patchNext v =>
    match s.outer with
    | .start => some {s with inner.ownNext := some v}
    | _ => none
  | .own => some {s with inner.ownThrow := true}
  | .replace fn => some {s with inner.prototype := fn}
  | .bind n => some {s with bound := some n}
  | .observe cmd want => do
    let (out,t) ← request s cmd
    if matchesResult want out then some t else none

def Did (s : State) (item : Instruction) (t : State) :=
  match item with
  | .observe cmd want => ∃ out, Requested s cmd (out,t) ∧ Checks want out
  | _ => step s item = some t

theorem step_iff {s item t} : step s item = some t ↔ Did s item t := by
  cases item with
  | observe cmd want =>
    constructor
    · intro ok
      obtain ⟨⟨out,u⟩,req,ok⟩ := unpack ok
      dsimp only at ok
      split at ok
      · rename_i success;cases ok
        exact ⟨out,requested_iff.mp req,comparison_iff.mp success⟩
      · cases ok
    · rintro ⟨out,req,passed⟩
      rw [step,requested_iff.mpr req]
      change (if matchesResult want out then some t else none) = _
      rw [comparison_iff.mpr passed];rfl
  | _ => exact Iff.rfl

def run : State → Program → Option State
  | s,[] => some s
  | s,item::xs => do run (← step s item) xs

inductive Ran : State → Program → State → Prop where
  | nil : Ran s [] s
  | cons (one : Did s item t) (rest : Ran t xs u) : Ran s (item::xs) u

theorem run_iff {s p t} : run s p = some t ↔ Ran s p t := by
  constructor
  · intro ok
    induction p generalizing s with
    | nil => cases ok;exact .nil
    | cons item p ih =>
      obtain ⟨u,one,tail⟩ := YieldDelegate.unpack ok
      exact .cons (step_iff.mp one) (ih tail)
  · intro proof
    induction proof with
    | nil => rfl
    | cons did _ ih => rw [run,step_iff.mpr did];exact ih

def initial : State := {inner := {guarded := false, initial := 0, prototype := .builtin}}
def Runs (p : Program) := ∃ t, Ran initial p t
def approved (p : Program) := (run initial p).isSome

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved]
  constructor
  · intro ok
    cases seen : run initial p with
    | none => rw [seen] at ok;cases ok
    | some t => exact ⟨t,run_iff.mp seen⟩
  · rintro ⟨t,seen⟩
    rw [run_iff.mpr seen];rfl

end JsProof.Test262.SmDispatch

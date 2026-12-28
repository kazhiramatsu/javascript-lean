import Test262TryForInOperation

/-!
A Script with no for-in command or no entered try is unsupported. Successful command composition threads normal values and stores, preserving the last nonempty value. The last element assignment provides the initial Script value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryForIn
open GeneratorMeta (unpack repack)
open TryLoop (Store)

def Command.isLoop : Command → Bool
  | .basic _ => false
  | _ => true

def advance (prior : TryLoop.Value) (out : TryFlow.Outcome Store TryLoop.Value) :
    Option (TryLoop.Value × Store) :=
  match out.1 with
  | .normal slot => some (slot.getD prior,out.2)
  | _ => none

def run (ctx : Context) : List Command → TryLoop.Value → Store → Option (TryLoop.Value × Store)
  | [],prior,s => some (prior,s)
  | cmd :: cs,prior,s => do
    let out ← cmd.run ctx [] s
    let (v,t) ← advance prior out
    run ctx cs v t

inductive Statements (ctx : Context) :
    List Command → TryLoop.Value → Store → TryLoop.Value → Store → Prop
  | done : Statements ctx [] v s v s
  | next : Command.Exec ctx [] s (.normal x,u) cmd →
    Statements ctx cs (x.getD v) u y t → Statements ctx (cmd :: cs) v s y t

theorem run_iff {ctx : Context} (valid : ctx.Valid) {cs v s y t} :
    run ctx cs v s = some (y,t) ↔ Statements ctx cs v s y t := by
  constructor
  · induction cs generalizing v s with
    | nil => intro ok;cases ok;exact .done
    | cons cmd cs ih =>
      rw [run]
      intro ok
      obtain ⟨⟨e,u⟩,one,ok⟩ := unpack ok
      obtain ⟨⟨w,m⟩,step,more⟩ := unpack ok
      cases e with
      | normal x => cases step;exact .next ((command_iff valid).mp one) (ih more)
      | _ => cases step
  · intro ok
    induction ok with
    | done => rfl
    | next one _ ih =>
      rw [run]
      exact repack ((command_iff valid).mpr one) (repack rfl ih)

theorem Statements.survives {ctx : Context} (valid : ctx.Valid) {cs v s y t}
    (ok : Statements ctx cs v s y t) : s.failed ≤ t.failed := by
  induction ok with
  | done => exact Nat.le_refl _
  | next one _ ih =>
    have hit := (command_iff valid).mpr one
    exact Nat.le_trans (Command.safe valid _ _ _ _ hit) ih

structure Program where
  xs : ThrowArray.Triple
  code : List Command
  deriving Lean.ToExpr

def start : Store := ({} : Store).put (.x 0) .undef

def check (p : Program) :=
  match prepare p.xs with
  | none => false
  | some ctx =>
    match run ctx p.code (.text p.xs.c) start with
    | some (.undef,t) => p.code.any Command.isLoop && decide (0 < t.tries) &&
                          decide (0 < t.compared) && decide (t.failed = 0)
    | _ => false

def Observed (p : Program) : Prop :=
  ∃ ctx t, prepare p.xs = some ctx ∧ ctx.Valid ∧
    ThrowArray.Built p.xs ConcatScripts.initial ctx.array ctx.heap ∧
    Statements ctx p.code (.text p.xs.c) start .undef t ∧
    p.code.any Command.isLoop = true ∧ 0 < t.tries ∧ 0 < t.compared ∧ t.failed = 0

theorem check_iff : check p = true ↔ Observed p := by
  unfold check
  constructor
  · intro ok
    cases ready : prepare p.xs with
    | none => rw [ready] at ok;cases ok
    | some ctx =>
      rw [ready] at ok
      obtain ⟨built,valid⟩ := prepared ready
      dsimp only at ok
      cases ran : run ctx p.code (.text p.xs.c) start with
      | none => rw [ran] at ok;cases ok
      | some pair =>
        cases pair with
        | mk v t =>
          rw [ran] at ok
          cases v with
          | undef =>
            dsimp only at ok
            rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
                decide_eq_true_eq,decide_eq_true_eq] at ok
            exact ⟨ctx,t,ready,valid,built,(run_iff valid).mp ran,
              ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩
          | _ => cases ok
  · rintro ⟨ctx,t,ready,valid,_,steps,loopFound,entered,compared,success⟩
    rw [ready]
    dsimp only
    rw [(run_iff valid).mpr steps]
    dsimp only
    rw [loopFound,decide_eq_true entered,decide_eq_true compared,decide_eq_true success]
    rfl

end JsProof.Test262.TryForIn

import FlowJumpCatchLoop

/-!
The VM source predicate asks for the actual assertion to succeed.
The tight budget, recorded catches and all-budget law follow from the
operational loop. A wrong expected count raises a fresh exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpCatchComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open TryLoopComposition (Actions Models Execution pump pump_eq)
open GeneratorMeta (V num strict truth flag)
open Values (Number Text)
open JumpCatch (ticks Final)
variable {s t : World} {p : Script} {r : TryFlow.Result V} {n fuel : Nat}

open JumpCatch (lex parse check)

def run (p : Script) (fuel : Nat) : Block World V :=
  (invoke p fuel).bind fun
    | .ok _ => .read fun s =>
      if strict (num s.x) (num p.expected)
      then .done (.normal (some .undef))
      else .done (.thrown (.object 0))
    | .error e => .done (.thrown e)

theorem run_eq (p : Script) (fuel : Nat) :
    effect (run p fuel) {} = JumpCatch.scriptRun p fuel := by
  rw [run,sequence,invoke_eq,JumpCatch.scriptRun]
  apply continue_eq
  rintro ⟨out,t⟩
  cases out with
  | error => rfl
  | ok =>
    dsimp only
    rw [effect,JumpCatch.verification]
    cases strict (num t.x) (num p.expected) <;> rfl

theorem run_iff :
    Trace (run p fuel) {} r t ↔ JumpCatch.scriptRun p fuel = some (r,t) := by
  rw [Trace,trace_iff,run_eq]

theorem wrong (lo : 2 ≤ p.limit) (hi : p.limit ≤ 2^53)
    (small : p.expected ≤ 2^53) (ne : ticks p ≠ p.expected) :
    ∃ t, Final p t ∧ t.x ≠ p.expected ∧
      Trace (run p (ticks p)) {} (.thrown (.object 0)) t := by
  obtain ⟨t,final,diff,hit⟩ := JumpCatch.counterexample lo hi small ne
  exact ⟨t,final,diff,run_iff.mpr hit⟩

def Observed (p : Script) :=
  2 ≤ p.limit ∧ p.limit ≤ 2^53 ∧ p.expected ≤ 2^53 ∧
  ∃ t, Trace (run p (ticks p)) {} (.normal (some .undef)) t

theorem reconstruct (lo : 2 ≤ p.limit) (hi : p.limit ≤ 2^53)
    (want : p.expected ≤ 2^53)
    (path : Trace (run p (ticks p)) {} (.normal (some .undef)) t) :
    completed p (ticks p) {} t ∧ Final p t ∧ ticks p = p.expected := by
  obtain ⟨u,cost,final⟩ := JumpCatch.reaches lo hi
  have actual := JumpCatch.actual hi want cost final
  by_cases eq : ticks p = p.expected
  · rw [ite_eq_left eq] at actual
    cases Option.some.inj ((run_iff.mp path).symm.trans actual)
    exact ⟨completed_iff.mpr cost,final,eq⟩
  · rw [ite_eq_right eq] at actual
    cases Option.some.inj ((run_iff.mp path).symm.trans actual)

theorem observed_iff : Observed p ↔ JumpCatch.Observed p := by
  constructor
  · rintro ⟨lo,hi,want,t,path⟩
    obtain ⟨run,final,_⟩ := reconstruct lo hi want path
    have cost := completed_iff.mp run
    exact ⟨lo,hi,want,t,cost,final,run_iff.mp path,cost.exact⟩
  · rintro ⟨lo,hi,want,t,_,_,ran,_⟩
    exact ⟨lo,hi,want,t,run_iff.mpr ran⟩

theorem check_iff : check p = true ↔ Observed p :=
  JumpCatch.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ JumpCatch.Pass strict src := by
  constructor
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,observed_iff.mp run⟩
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,observed_iff.mpr run⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  JumpCatch.replay (pass_iff.mp ok)

end JsProof.Test262.JumpCatchComposition

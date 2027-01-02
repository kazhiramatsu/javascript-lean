import FlowJumpSumLoop

/-!
The VM starts with i = 1 and sum = 0. A sufficient bound comes from
the loop limit alone. The final state, exact cost and comparison on
that state are derived independently of the supplied expectation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpSumComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open TryLoopComposition (Actions Models Execution pump pump_eq)
open GeneratorMeta (V num strict truth flag)
open Values (Number Text)
open JumpSum (Mode sums skipped triangle output)
variable {s t : World} {mode : Mode} {p : Script} {r : TryFlow.Result V}
  {limit n fuel : Nat}

open JumpSum (lex parse check)

def compute (p : Script) (fuel : Nat) :=
  pump (loop p.limit p.mode) fuel true .undef

theorem executed (safe : JumpSum.Safe p) :
    Execution (loop p.limit p.mode) (output p).i true .undef ⟨1,0⟩
      (.normal (some .undef),output p) :=
  (TryLoopComposition.execution_iff (model ..)).mpr (JumpSum.full safe)

theorem threshold (safe : JumpSum.Safe p) (fuel : Nat) :
    effect (compute p fuel) ⟨1,0⟩ =
      if (output p).i ≤ fuel then some (.normal (some .undef),output p) else none :=
  TryLoopComposition.exact (model ..) (executed safe) fuel

theorem enough (safe : JumpSum.Safe p) : (output p).i ≤ p.limit+1 := by
  have h := safe.2.1
  unfold JumpSum.terms at h
  unfold JumpSum.output
  cases m : p.mode with
  | skipAll => exact Nat.le_refl _
  | stopAfter k => rw [m] at h; exact Nat.le_trans h (Nat.le_succ _)

def run (p : Script) : Code World Unit :=
  (compute p (p.limit+1)).bind fun
    | .normal (some (.primitive .undef)) => .read fun t =>
      insist (JumpSum.compare p t) (.done ())
    | _ => .blocked "expected normal loop exit"

theorem run_iff (safe : JumpSum.Safe p) :
    Trace (run p) ⟨1,0⟩ () t ↔ JumpSum.compare p (output p) = true ∧ t = output p := by
  rw [Trace,trace_iff,run,sequence,threshold safe,ite_eq_left (enough safe)]
  change effect (insist (JumpSum.compare p (output p)) (.done ())) (output p) = _ ↔ _
  cases JumpSum.compare p (output p) with
  | false => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | true =>
    constructor
    · intro h
      change some ((),output p) = some ((),t) at h
      cases h;exact ⟨rfl,rfl⟩
    · rintro ⟨_,rfl⟩;rfl

def Observed (p : Script) :=
  JumpSum.Safe p ∧ ∃ t, Trace (run p) ⟨1,0⟩ () t

theorem observed_iff : Observed p ↔ JumpSum.Observed p := by
  constructor
  · rintro ⟨safe,t,path⟩
    have cost := (TryLoopComposition.execution_iff (model ..)).mp (executed safe)
    exact ⟨safe,cost,((run_iff safe).mp path).1,cost.exact⟩
  · rintro ⟨safe,_,ok,_⟩
    exact ⟨safe,_,(run_iff safe).mpr ⟨ok,rfl⟩⟩

theorem check_iff : check p = true ↔ Observed p :=
  JumpSum.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ JumpSum.Pass strict src := by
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
  JumpSum.replay (pass_iff.mp ok)

end JsProof.Test262.JumpSumComposition

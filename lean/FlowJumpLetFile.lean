import FlowJumpLetRun

/-!
The VM reads the total from its actual exit store. A successful run
recovers the exact count, all prefix increments and the original
certificate for every fuel, including insufficient fuel.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpLetComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open TryLoopComposition (Actions Models Execution pump pump_eq)
open GeneratorMeta (V num strict truth flag)
open Values (Number Text)
open JumpLet (Simple Nested Body initial shadow ticks innerResult output)
variable {s t : World} {p : Script} {r : TryFlow.Result V} {n fuel : Nat}
  {x : Block World V} {a : JumpLet.Action}

open JumpLet (lex parse check)

def run (p : Script) : Code World Unit :=
  (launch p (p.limit+1)).bind fun
    | .normal (some _) => .read fun t => insist (JumpLet.compare p t) (.done ())
    | _ => .blocked "unexpected completion from let loop"

theorem run_iff (ok : JumpLet.Safe p) :
    Trace (run p) start () t ↔ JumpLet.compare p (output p) = true ∧ t = output p := by
  obtain ⟨_,_,all⟩ := executed ok
  rw [Trace,trace_iff,run,sequence,all,ite_eq_left (Nat.le_refl _)]
  change effect (insist (JumpLet.compare p (output p)) (.done ())) (output p) = _ ↔ _
  cases JumpLet.compare p (output p) with
  | false => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | true =>
    constructor
    · intro h
      change some ((),output p) = some ((),t) at h
      cases h;exact ⟨rfl,rfl⟩
    · rintro ⟨_,rfl⟩;rfl

def Observed (p : Script) := JumpLet.Safe p ∧ ∃ t, Trace (run p) start () t

theorem observed_iff : Observed p ↔ JumpLet.Observed p := by
  constructor
  · rintro ⟨ok,t,path⟩
    obtain ⟨v,flow,all⟩ := executed ok
    have ordinary := (TryLoopComposition.execution_iff (modelX p)).mp flow
    exact ⟨ok,⟨v,ordinary,fun fuel => (launch_eq p fuel).symm.trans (all fuel)⟩,
      ((run_iff ok).mp path).1,fun _ => JumpLet.exact_prefix ok.1 ok.2.1⟩
  · rintro ⟨ok,_,same,_⟩
    exact ⟨ok,_,(run_iff ok).mpr ⟨same,rfl⟩⟩

theorem check_iff : check p = true ↔ Observed p :=
  JumpLet.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ JumpLet.Pass strict src := by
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
  JumpLet.replay (pass_iff.mp ok)

end JsProof.Test262.JumpLetComposition

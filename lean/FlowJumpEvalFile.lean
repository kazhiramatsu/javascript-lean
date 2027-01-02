import FlowJumpEvalRaise

/-!
Catch the same fresh SyntaxError object and run the instanceof test
in the caller realm. The second increment and both sentinel failures
are skipped. Unrecognized text cannot produce a successful execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpEvalComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open TryLoopComposition (Actions Models Execution pump pump_eq)
open GeneratorMeta (V num strict truth flag)
open Values (Number Text)
open JumpEval (enclosing decode invalid entering enterEval exception afterX allocateError Jump)
variable {s t : World} {p : Text} {j : Jump} {v : V} {r : TryFlow.Result V}

open JumpEval (lex parse check)

def probe (v : V) : Code World (Except V V) :=
  .read fun t => fetch (t.world.instanceTest v 0) fun found =>
    .done (.ok (flag (!found)))

theorem probe_eq (v s) : effect (probe v) s = JumpEval.instanceTest v s := by
  rw [probe,effect,Flow.Linear.lookup,JumpEval.instanceTest];rfl

def handler (v : V) : Block World V :=
  .read fun s => .write {s with caught := v::s.caught}
    (IfChoiceComposition.select .undef truth (probe v) failure (.done (.normal none)))

theorem handler_eq : TryFlowComposition.Handles (some handler) (some JumpEval.handler) := by
  intro v s
  rw [handler,effect,effect,JumpEval.handler]
  apply IfChoiceComposition.select_eq (probe_eq v) <;> intro w <;> rfl

def run (code : Text) :=
  TryFlowComposition.protect .undef (block code) (some handler) none

theorem run_iff :
    Trace (run p) s r t ↔
      TryFlow.Execution .undef (JumpEval.block p) (some JumpEval.handler) none s (r,t) :=
  TryFlowComposition.protect_iff (block_eq p) handler_eq (f := none) (d := none) trivial

theorem skips (parsed : decode p = some j) (small : s.x+1 ≤ 2^53) :
    Trace (block p) s (.thrown (exception s)) (entering p (afterX s)) ∧
    (entering p (afterX s)).y = s.y ∧ (entering p (afterX s)).failed = s.failed :=
  ⟨trace_iff.mpr ((block_eq p s).trans (JumpEval.skips_sentinel parsed s small)),rfl,rfl⟩

theorem unsupported (bad : decode p = none) : effect (run p) {} = none := by
  rw [run,TryFlowComposition.protect_eq (block_eq p) handler_eq (f := none) (d := none) trivial]
  have step : JumpEval.body p {} = none := by
    unfold JumpEval.body JumpEval.sequence JumpEval.perform
    rw [bad];rfl
  have action : (JumpEval.loop p ["LABEL1"]).body {} = none := by
    change TryLoop.adapt ["LABEL1"] (JumpEval.body p) {} = _
    rw [TryLoop.adapt,step]; rfl
  have tick : (JumpEval.loop p ["LABEL1"]).step false .undef {} = none := by
    rw [TryLoop.Loop.step,action];rfl
  have loop : (JumpEval.loop p ["LABEL1"]).run 1 false .undef {} = none := by
    rw [TryLoop.Loop.run,tick];rfl
  have marked : TryFlow.withLabel "LABEL1"
      (fun ls => (JumpEval.loop p ls).run 1 false .undef) [] {} = none := by
    rw [TryFlow.withLabel,List.nil_append,loop];rfl
  rw [TryFlow.run,JumpEval.block,JumpEval.sequence,marked];rfl

def Observed (code : Text) := ∃ t, Trace (run code) {} (.normal (some .undef)) t

theorem observed_iff : Observed p ↔ JumpEval.Observed p := by
  constructor
  · rintro ⟨t,path⟩
    cases read : decode p with
    | none =>
      have hit := trace_iff.mp path
      rw [unsupported read] at hit
      cases hit
    | some j => exact JumpEval.complete read
  · rintro ⟨_,_,_,_,_,_,ran,_⟩
    exact ⟨_,run_iff.mpr ran⟩

theorem after (path : Trace (run p) {} (.normal (some .undef)) t) :
    t = JumpEval.post {} p ∧ t.attempts = [p] ∧ t.caught = [exception {}] ∧
    t.world.instanceTest (exception {}) 0 = some true ∧ t.failed = 0 := by
  have eq := JumpEval.execution_unique (observed_iff.mp ⟨t,path⟩)
    (TryFlow.run_iff.mpr (run_iff.mp path))
  cases eq
  exact ⟨rfl,rfl,rfl,JumpEval.syntaxInstance.1,rfl⟩

theorem check_iff : check p = true ↔ Observed p :=
  JumpEval.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ JumpEval.Pass strict src := by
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
  JumpEval.replay (pass_iff.mp ok)

end JsProof.Test262.JumpEvalComposition

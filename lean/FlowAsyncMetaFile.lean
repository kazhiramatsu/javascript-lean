import FlowAsyncMetaObserve

/-! The helper and code generation policy is part of the file interface.
    Dynamic creation retains the original host permission assumption. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncMetaComposition
open Values (Datum)
open Objects (ObjectId Object Key Descriptor)
open GeneratorMeta (World V Command Event)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open GeneratorMetaComposition (Code driver driver_iff)
open AsyncMeta (Policy Input ObservedLoop)

open AsyncMeta (Tokens lexAll parse initial)
open Flow.VM (start)

def Trace (policy : Policy) (p : AsyncMeta.Program) (r : Receipt) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (start (run policy p) (initial policy.helpers)) (start (.done r) t)

def Success (policy : Policy) (p : AsyncMeta.Program) : Prop := ∃ r t, Trace policy p r t

def Pass (policy : Policy) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Success policy p

variable {p : AsyncMeta.Program} {policy : Policy} {strict : Bool} {effective : String}

theorem success_iff : Success policy p ↔
    (∀ cmd ∈ p.commands, AsyncMeta.safe cmd = true) ∧ AsyncMeta.Success p policy := by
  constructor
  · rintro ⟨r,t,trace⟩
    obtain ⟨auth,obs,valid,ran,seen,_⟩ := run_iff.mp (Flow.VM.execution_iff.mp trace)
    exact ⟨valid,auth,obs,_,_,ran,ran.count,seen⟩
  · rintro ⟨valid,auth,obs,es,s,ran,_,seen⟩
    let values := AsyncMeta.inputs s (p.loop.getD [])
    exact ⟨⟨es,s,values.1⟩,values.2,Flow.VM.execution_iff.mpr (run_iff.mpr
      ⟨auth,obs,valid,ran,seen,rfl⟩)⟩

theorem checked : AsyncMeta.check p policy = true ↔ Success policy p :=
  AsyncMeta.check_exact.trans success_iff.symm

theorem policy_unique {a b : Policy} (x : Success a p) (y : Success b p) : a = b :=
  AsyncMeta.policy_unique (checked.mpr x) (checked.mpr y)

theorem pass_iff : Pass policy strict effective ↔ AsyncMeta.Pass policy strict effective := by
  constructor
  · rintro ⟨ts,p,lex,read,run⟩
    exact ⟨ts,p,lex,read,success_iff.mp run⟩
  · rintro ⟨ts,p,lex,read,run⟩
    exact ⟨ts,p,lex,read,success_iff.mpr run⟩

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : AsyncMeta.check p policy = true) (strict : Bool) :
    Pass policy strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,checked.mp ok⟩

theorem unique {r r' : Receipt} {t t' : World}
    (left : Trace policy p r t) (right : Trace policy p r' t') : (r,t) = (r',t') :=
  Option.some.inj ((Flow.Linear.trace_iff.mp left).symm.trans (Flow.Linear.trace_iff.mp right))

theorem Pass.effects (file : Pass policy strict effective) :
    ∃ ts p r t, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
      Trace policy p r t ∧ p.policy = policy ∧
      Runs machine (driver p.commands) (initial policy.helpers) r.events r.before ∧
      r.events.length = (p.commands.filter Command.observes).length ∧
      Runs machine (loop p.loop) r.before r.receivers t ∧
      r.receivers.length = (p.loop.getD []).length := by
  obtain ⟨ts,p,lex,read,r,t,trace⟩ := file
  obtain ⟨auth,_,_,ran,seen,assigned⟩ := run_iff.mp (Flow.VM.execution_iff.mp trace)
  have count := AsyncMeta.inputs_count (p.loop.getD []) r.before
  rw [assigned] at count
  exact ⟨ts,p,r,t,lex,read,trace,auth,driver_iff.mpr ran,ran.count,loop_iff.mpr ⟨seen,assigned⟩,count⟩

end JsProof.Test262.AsyncMetaComposition

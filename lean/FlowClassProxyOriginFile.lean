import FlowClassProxyOriginStep
import FlowClassJournal

/-! Link every operation to the file's existing lexical certificate
    and host count. Include setup in the trace, with the exact event
    sequence and the state after the last operation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ProxyOrigin.OriginFlow
open Objects
open GeneratorMeta (V key)
open Flow.Linear (effect machine sequence fetch insist lookup test)
open Flow.Linear.Commands (receipt)

def commands := Flow.Batches.compile instruction

theorem commands_effect (cs s) :
    effect (commands cs) s = execute s cs := by
  refine Flow.Linear.Journal.exact_run step_effect (fun _ => rfl) ?_ cs s
  intro h c rest
  rw [execute]
  cases step h c with
  | none => rfl
  | some pair =>
    rcases pair with ⟨es,t⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases execute t rest <;> rfl

theorem ran {cs s es t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (commands cs) s)
      (Flow.VM.start (.done es) t) ↔ Ran s cs (es,t) := by
  rw [Flow.Linear.trace_iff,commands_effect,execute_iff]

theorem append {cs ds s es t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (commands (cs ++ ds)) s)
      (Flow.VM.start (.done es) t) ↔
      ∃ xs u ys, Ran s cs (xs,u) ∧ Ran u ds (ys,t) ∧ es = xs ++ ys := by
  rw [commands,Flow.Linear.Journal.append]
  constructor
  · rintro ⟨xs,u,ys,a,b,e⟩
    exact ⟨xs,u,ys,ran.mp a,ran.mp b,e⟩
  · rintro ⟨xs,u,ys,a,b,e⟩
    exact ⟨xs,u,ys,ran.mpr a,ran.mpr b,e⟩

def compile (p : Program) : Code (List Event) :=
  (prepare p.plan).bind fun _ => commands p.commands

def Executed (p : Program) (es : List Event) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (compile p) (initial p.plan)) (Flow.VM.start (.done es) t)

theorem compiled (p : Program) :
    effect (compile p) (initial p.plan) = p.run := by
  rw [compile,sequence,prepared,Program.run]
  cases p.plan.start with
  | none => rfl
  | some s => exact commands_effect _ s

theorem executed_iff {p es t} :
    Executed p es t ↔ ∃ s, p.plan.start = some s ∧ Ran s p.commands (es,t) := by
  rw [Executed,Flow.Linear.trace_iff,compiled,Program.run]
  constructor
  · intro ok
    obtain ⟨s,a,b⟩ := GeneratorMeta.unpack ok
    exact ⟨s,a,execute_iff.mp b⟩
  · rintro ⟨s,a,b⟩
    exact GeneratorMeta.repack a (execute_iff.mpr b)

theorem count {p es t} (ok : Executed p es t) :
    es.length = (p.commands.filter Command.observes).length := by
  obtain ⟨_,_,h⟩ := executed_iff.mp ok
  exact h.count

def Success (p : Program) (hosts : Nat) : Prop :=
  p.plan.origin.hosts = hosts ∧ p.commands.any Command.observes = true ∧
    ∃ es t, Executed p es t

theorem success_iff {p hosts} : Success p hosts ↔ p.Success hosts := by
  constructor
  · rintro ⟨hosts,observed,es,t,ok⟩
    obtain ⟨s,a,b⟩ := executed_iff.mp ok
    exact ⟨hosts,observed,s,es,t,a,b,count ok⟩
  · rintro ⟨hosts,observed,s,es,t,a,b,_⟩
    exact ⟨hosts,observed,es,t,executed_iff.mpr ⟨s,a,b⟩⟩

def Pass (hosts : Nat) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Success p hosts

theorem pass_iff {hosts strict effective} :
    Pass hosts strict effective ↔ ProxyOrigin.Pass hosts strict effective := by
  constructor
  · rintro ⟨ts,p,l,r,h⟩
    exact ⟨ts,p,l,r,success_iff.mp h⟩
  · rintro ⟨ts,p,l,r,h⟩
    exact ⟨ts,p,l,r,success_iff.mpr h⟩

end JsProof.Test262.ProxyOrigin.OriginFlow

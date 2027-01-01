import FlowClassProxyLinkStep
import FlowClassProxyLinkOrder

/-! Complete script correspondence, including the actual sequence of
    trap calls, observed failures and the post-state of every command. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10500
namespace JsProof.Test262.ProxyPrototype.LinkFlow
open Objects
open GeneratorMeta (V Store key str flag num)
open ProxyCall (Env bind change dataObject arrayObject)
open Flow.Linear (sequence fetch insist emit machine effect_of_implements)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate

def compile := Flow.Batches.compile command

theorem compiled (cs s) : Flow.Linear.effect (compile cs) s = execute s cs := by
  apply Flow.Linear.Journal.exact_run stepped (fun _ => rfl)
  intro h c rest
  rw [execute]
  cases step h c with
  | none => rfl
  | some pair =>
    rcases pair with ⟨_,u⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases execute u rest <;> rfl

def Traced (s : World) (cs : List Command) (es : Log) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile cs) s)
    (Flow.VM.start (.done es) t)

theorem traced_iff {s cs es t} : Traced s cs es t ↔ Ran s cs (es,t) := by
  rw [Traced,Flow.Linear.trace_iff,compiled,execute_iff]

theorem joined {s xs ys es t} :
    Traced s (xs ++ ys) es t ↔
    ∃ left m right, Traced s xs left m ∧ Traced m ys right t ∧ es = left ++ right :=
  Flow.Linear.Journal.append

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p events t, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.commands.any Command.observes = true ∧ Traced {} p.commands events t ∧
    (!t.links.isEmpty) = true

theorem pass_iff {strict effective} :
    Pass strict effective ↔ ProxyPrototype.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,events,t,lex,parsed,seen,run,nonempty⟩
    exact ⟨ts,p,lex,parsed,seen,events,t,traced_iff.mp run,nonempty⟩
  · rintro ⟨ts,p,lex,parsed,seen,events,t,run,nonempty⟩
    exact ⟨ts,p,events,t,lex,parsed,seen,traced_iff.mpr run,nonempty⟩

end JsProof.Test262.ProxyPrototype.LinkFlow

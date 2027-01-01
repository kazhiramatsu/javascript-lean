import FlowClassTrapFile
import Test262ProxyEffectsFacts

/-! A handler installs a writable, fixed property. Reporting
    a non-writable result then fails the invariant check. The next
    statement still observes the increment and the installed property. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ProxyEffects.EffectsFlow
open Objects
open GeneratorMeta (V key str num flag)
open Values (Text)
open Flow.Linear (effect machine sequence fetch insist isolate)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)

theorem survived {s : World} {x : String} {k : Key} {fields : Fields}
    (reg : s.plan.register = .counter x)
    (h : s.plan.trap = ⟨.defineProperty,.defineCount stillWritable,.scalar (flag true)⟩)
    (room : s.count < 9007199254740991)
    (missing : s.target.own k = none) (openTarget : s.target.extensible = true)
    (fixed : fields.writable = some false) :
    ∃ t, Flow.VM.Trace Flow.Linear.expansion
      (Flow.VM.start (commands [.observe (.invoke (.define k fields)) .typeError,
        .observe .tracked (.same (num (s.count+1)))]) s)
      (Flow.VM.start (.done [.typeError,.same (num (s.count+1))]) t) ∧
      t.target.own k = some (.data .undef true false false) ∧ t.count = s.count+1 :=
  ⟨installed s k,ran.mpr (retained_count reg
    (definition_rejected h room missing openTarget fixed)),installed_own,rfl⟩

end JsProof.Test262.ProxyEffects.EffectsFlow

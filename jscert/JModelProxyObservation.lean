import JModelFiles
import FlowClassProxyLinkFile
import FlowClassReflectFile
import FlowPromiseTailFile
import FlowTemporalCalendarInputFile

/-!
Recover the exact observation and integrity guards as well as the
user-visible effects. Calendar input also quantifies over hosts.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem proxy_prototype :
    ProxyPrototype.Pass mode src ↔
      Accepted sys s ProxyPrototype.lexAll ProxyPrototype.parse mode src
        (fun p => ∃ events t, p.commands.any ProxyPrototype.Command.observes = true ∧
          ProxyPrototype.LinkFlow.Traced {} p.commands events t ∧ (!t.links.isEmpty) = true) := by
  rw [accepted_iff, ← ProxyPrototype.LinkFlow.pass_iff]
  constructor
  · rintro ⟨ts,p,events,t,lex,parsed,run⟩
    exact ⟨ts,p,lex,parsed,events,t,run⟩
  · rintro ⟨ts,p,lex,parsed,events,t,run⟩
    exact ⟨ts,p,events,t,lex,parsed,run⟩

theorem reflect_abrupt {helper} :
    ReflectAbrupt.Pass helper mode src ↔
      Accepted sys s ReflectAbrupt.lexAll ReflectAbrupt.parse mode src
        (fun p => ∃ h, (!helper && p.any ReflectAbrupt.observation) = true ∧
          ReflectAbrupt.AbruptFlow.Executed ReflectAbrupt.fresh p h) := by
  rw [accepted_iff, ← ReflectAbrupt.AbruptFlow.pass_iff]
  constructor
  · rintro ⟨ts,p,h,lex,safe,parsed,run⟩
    exact ⟨ts,p,lex,DescriptorScripts.guard_then.mpr ⟨safe,parsed⟩,h,run⟩
  · rintro ⟨ts,p,lex,parsed,h,run⟩
    obtain ⟨safe,read⟩ := ReflectAbrupt.parsed parsed
    exact ⟨ts,p,h,lex,safe,read,run⟩

theorem temporal_calendar_input :
    TemporalCalendarInput.Certified mode src ↔
      Accepted sys s TemporalCalendarInput.lexAll TemporalCalendarInput.parse mode src
        (fun p => TemporalCalendarInputComposition.File mode p ∧
          ∀ env : Objects.Temporal.CalendarId.Host, ∃ t,
            TemporalCalendarInputComposition.Realized mode env p t) := by
  rw [accepted_iff, ← TemporalCalendarInputComposition.certified_iff]
  rfl

theorem promise_tail_completion :
    PromiseTail.Pass mode src ↔
      Accepted sys s PromiseTail.lexAll PromiseTail.parse mode src
        (fun p => ∃ t, PromiseTailComposition.Trace false false p t) := by
  rw [← PromiseTailComposition.pass_iff]
  exact execution

end JsProof.JSCert.Registered.Files

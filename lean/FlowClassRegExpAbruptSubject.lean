import FlowClassRegExpAbruptFields
import FlowClassRegExpSharedEngine

/-! The method lookup occurs before argument construction. Both
    exec and test attempt ToString before accessing lastIndex. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpThrow.AbruptFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine Confirms expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open RegExpCursor (Context Method)
open RegExpMatch.AccessFlow (checked check_effect assign assigned assign_effect)
open StringCast (Fields Registry Initialized)
open StringCast.CastFlow (initialized_iff loadPlan loadPlan_iff models conversion)
open Values (Text)
variable {c : Context} {m : Method} {x : StringCast.Frame} {h t : World}
  {e v : V} {s : Text} {fs : Fields}

open Flow.PatternActions (text coerced)
open RegExpProtocol.ProtocolFlow (base base_models)
open StringMatchIterator (builtinExec)

def hooks (c : Context) (ms : Registry) : Method → Flow.Coercion.Methods StringScripts.State Empty Empty
  | .exec => conversion ms
  | .test => (Flow.PatternProtocol.install (base ms) (ops ms) c.slots builtinExec).conversion

theorem installed (c ms m) :
    Flow.Coercion.Models machine (hooks c ms m) (coercion c ms m).conversion := by
  cases m with
  | exec => exact models ms
  | test => exact (Flow.PatternProtocol.installed (base_models ms) c.slots builtinExec).conversion

def input (c : Context) (m : Method) (fs : Fields) : Code V :=
  (RegExpMatch.AccessFlow.check (m.lookup c.id)).bind fun _ =>
    usingFields fs fun ms arg =>
      (text (hooks c ms m) (coercion c ms m) arg).bind reason

theorem converted {ms} :
    Runs machine ((text (hooks c ms m) (coercion c ms m) v).bind reason) h e t ↔
      RegExpCore.ConversionThrow (coercion c ms m) h v e t := by
  rw [reason_iff]
  exact coerced (ops := coercion c ms m) (installed c ms m)

theorem input_iff : Runs machine (input c m fs) h e t ↔ Subject c m h fs e t := by
  rw [input,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,lookup,action⟩
    obtain ⟨yes,rfl⟩ := (check_effect ..).run.mp lookup
    obtain ⟨arg,f,init,failed⟩ := using_iff.mp action
    have thrown := converted.mp failed
    exact ⟨checked.mp yes,arg,f,init,thrown,input_call thrown⟩
  rintro ⟨found,arg,f,init,failed,_⟩
  exact ⟨(),_,(check_effect ..).run.mpr ⟨checked.mpr found,rfl⟩,
    using_iff.mpr ⟨arg,f,init,converted.mpr failed⟩⟩

theorem subject_iff : Runs machine (input c m fs) h e t ↔ subject c m h fs = some (e,t) := by
  rw [input_iff]
  refine ⟨?_,subject_failed⟩
  rintro ⟨found,arg,f,init,failed,_⟩
  rw [subject,ite_eq_left (checked.mpr found)]
  exact Assign.bind_some_iff.mpr ⟨(arg,f),initialized_iff.mpr init,
    failure_iff.mpr (Strings.coerce_iff.mpr failed)⟩

end JsProof.Test262.RegExpThrow.AbruptFlow

import FlowClassRegExpAbruptAccess

/-! The position is an object, assigned through ordinary Set and
    recovered by Get before ToNumber invokes its conversion hook. Keep
    the final heap from that hook when control transfers to catch. -/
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

open Flow.PatternActions (number coerced)

def position (c : Context) (m : Method) (fs : Fields) (s : Text) : Code V :=
  usingFields fs fun ms val =>
    (assign c.id RegExpExec.lastKey val).bind fun _ =>
      (inspect c ms m val s).bind fun _ =>
        (number (conversion ms) (ops ms).strings val).bind reason

theorem failed_iff :
    Runs machine ((number (conversion x.methods) (ops x.methods).strings v).bind reason) x.heap e t ↔
      Failed x v e t := by
  rw [reason_iff]
  exact coerced (ops := (ops x.methods).strings) (models x.methods)

theorem position_iff :
    Runs machine (position c m fs s) h e t ↔ Offset c m h fs s e t := by
  rw [position,using_iff]
  constructor
  · rintro ⟨arg,f,init,ran⟩
    obtain ⟨_,w,write,rest⟩ := Runs.bind_iff.mp ran
    obtain ⟨_,_,seen,bad⟩ := Runs.bind_iff.mp rest
    have put := assigned.mp ((Flow.Linear.Commands.exact_run (assign_effect ..)).mp write)
    obtain ⟨valid,same⟩ := (inspect_iff (x := {f with heap := w})).mp seen
    rw [same] at bad
    have failed := (failed_iff (x := {f with heap := w})).mp bad
    exact ⟨arg,f,w,init,put,valid,failed,offset_call valid failed⟩
  rintro ⟨arg,f,w,init,put,valid,failed,_⟩
  exact ⟨arg,f,init,.bind
    ((Flow.Linear.Commands.exact_run (assign_effect ..)).mpr (assigned.mpr put))
    (.bind ((inspect_iff (x := {f with heap := w})).mpr ⟨valid,rfl⟩) (failed_iff.mpr failed))⟩

theorem offset_iff :
    Runs machine (position c m fs s) h e t ↔ offset c m h fs s = some (e,t) := by
  rw [position_iff]
  refine ⟨?_,offset_failed⟩
  rintro ⟨arg,f,w,init,put,valid,failed,_⟩
  apply Assign.bind_some_iff.mpr
  refine ⟨(arg,f),initialized_iff.mpr init,?_⟩
  apply Assign.bind_some_iff.mpr
  refine ⟨w,assigned.mpr put,?_⟩
  rw [access,Strings.allowed_iff.mpr valid.valid,valid.supported,checked.mpr valid.method,
    checked.mpr valid.exec,checked.mpr valid.get]
  exact failure_iff.mpr (Strings.coerce_iff.mpr failed)

end JsProof.Test262.RegExpThrow.AbruptFlow

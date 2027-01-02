import FlowClassWordBinding

/-! The inherited exec does not affect species selection or conversion of either string. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpWord.BindingFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine isolate expectTrue Confirms)
open RegExpActions.AdvanceFlow (read read_iff)
open RegExpContext.ContextFlow (Plan heapCell allocate)
open RegExpIterator (flags)
open RegExpIterator.CloneFlow (test accepted method located select selected observedFlags
  observed prepared prepared_run allocated)
open Strings.Composition (text)
open StringScripts (World getter proto)
open StringScripts.StringFlow (Code V fire fires)
variable {b : Binding} {s : Text} {g : Bool} {r : StringFlags.Realm}

def coerce (s : Text) : Plan Unit :=
  test (fun _ => Flow.PatternActions.text StringCalls.ArgumentFlow.methods
    StringCalls.ops (text s)) s

theorem coerced (ok : Strings.Coerced StringCalls.ops r.heap (text s)
    .string StringScripts.codec.asText (.normal s,r.heap)) : Runs machine (coerce s) r () r :=
  accepted ((Flow.PatternActions.text_iff (ops := StringCalls.ops)
    StringCalls.ArgumentFlow.models _).mpr (Strings.coerce_iff.mpr ok))

def selectClone (i : ObjectId) (s : Text) (g : Bool) : Plan Unit :=
  (method i).bind fun _ =>
  (coerce s).bind fun _ =>
  (select i).bind fun _ =>
  (observedFlags i g).bind fun _ =>
  (coerce (flags g)).bind fun _ => prepared i g

theorem selected_clone (ok : Reloaded b s g) :
    Runs machine (selectClone (b.first g).1 s g) (b.first g).2 () (b.first g).2 :=
  .bind (located ok.selection) (.bind (coerced ok.subject)
    (.bind (selected ok.selection) (.bind (observed ok.selection)
      (.bind (coerced ok.flagsText) (prepared_run ok.selection)))))

theorem subject_valid (ok : Reloaded b s g) : Text.Representable s :=
  Strings.representable (ops := StringCalls.ops) (v := text s) (Strings.coerce_iff.mpr ok.subject)

end JsProof.Test262.RegExpWord.BindingFlow

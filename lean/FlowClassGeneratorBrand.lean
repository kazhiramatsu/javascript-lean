import FlowClassGeneratorLookup

/-! Check IsRegExp and the internal slot on the original receiver,
    even though the following prototype access targets the constructor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpIterator.CloneFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode)
open StringFlags (Realm Scope)
open StringMatchIterator (ctor species)
open StringFlags.FlagFlow (handler handles methods methods_models)
open RegExpCoercion.CoerceFlow (native native_iff)
open PrimitiveHome (key)
variable {r : Realm} {g : Bool} {i : ObjectId} {s : Text}

def prepared (i : ObjectId) (g : Bool) : Plan Unit :=
  (test (fun sc => StringFlags.FlagFlow.probe sc (.object i)) true).bind fun _ =>
  .read fun r =>
    (expectTrue (decide (StringFlags.original r.scope i = some (flags g)))).bind fun _ =>
      property ctor (key "prototype") (.object StringFlags.prototype)

theorem prepared_run (ok : Selected g i r) : Runs machine (prepared i g) r () r :=
  .bind (accepted ((StringFlags.FlagFlow.probe_iff ..).mpr ok.regexp))
    (.read (.bind ((Confirms.test ..).run.mpr ⟨decide_eq_true ok.branded,rfl⟩) (fetched ok.proto)))

def identify (i : ObjectId) (s : Text) (g : Bool) : Plan Unit :=
  (method i).bind fun _ =>
  (coerce s).bind fun _ =>
  (select i).bind fun _ =>
  (observedFlags i g).bind fun _ =>
  (coerce (flags g)).bind fun _ =>
    prepared i g

theorem identified {p c} (ok : Cloned p s g c) (eq : c.subject = s) :
    Runs machine (identify (original g).1 s g) (original g).2 () (original g).2 := by
  have subject := ok.subject
  rw [eq] at subject
  exact .bind (located ok.selected) (.bind (coerced subject)
    (.bind (selected ok.selected) (.bind (observed ok.selected)
      (.bind (coerced ok.flagsText) (prepared_run ok.selected)))))

end JsProof.Test262.RegExpIterator.CloneFlow

import FlowClassRegExpFlagWriteTerm
import FlowClassRegExpFlagErase

/-! The sloppy setter result and the helper's SameValue observation
    are different bits. Preserve both, the readback and the final value
    after a possible restoration. Strict assignment is a separate trace. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlagWrite.WriteFlow
open Objects
open Values (Datum Text)
open Flow.Linear (machine effect sequence isolate isolate_eq Cell insist expectTrue Confirms)
open StringFlags (Scope Realm Literal prototype origin create reading)
open StringFlags.FlagFlow (handler handles)
open StringScripts (World)
open StringScripts.StringFlow (V)
open RegExpFlags (Flag)
open RegexpFlagProperty (Site)
open RegexpFlagAccess (Standard)
open RegexpFlagAccess.AccessFlow (valueAt valueAt_effect)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)

def attempt (i : ObjectId) (f : Flag) (v : Datum) : Plan (Objects.Completion Bool) :=
  .read fun r => heapCell.embed
    (Flow.OrdinaryAccess.set (handler r.scope) i f.key (.primitive v) (.object i) 3)

def strict (i : ObjectId) (f : Flag) (v : Datum) : Plan (Objects.Completion V) :=
  .read fun r => heapCell.embed
    (Flow.OrdinaryAccess.strict (handler r.scope) i f.key (.primitive v) (.object i) 3)

def restore (i : ObjectId) (f : Flag) : Plan Unit :=
  (heapCell.embed (Flow.ObjectEffect.lift (fun h => Properties.delete h i f.key))).bind fun
  | .normal true => .done ()
  | _ => .blocked "delete failed"

structure Observation where
  old : Datum
  set : Bool
  readback : Datum
  reported : Bool
  last : Datum

def trial (i : ObjectId) (f : Flag) (v : Datum) : Plan Observation :=
  (valueAt i f.key).bind fun
  | .normal (.primitive old) => (attempt i f v).bind fun
    | .normal ok => (valueAt i f.key).bind fun
      | .normal (.primitive actual) =>
        let reported := Harness.same actual v
        (if reported then restore i f else .done ()).bind fun _ =>
          (valueAt i f.key).bind fun
          | .normal (.primitive last) => .done ⟨old,ok,actual,reported,last⟩
          | _ => .blocked "expected final value"
      | _ => .blocked "expected readback"
    | _ => .blocked "abrupt helper assignment"
  | _ => .blocked "expected initial flag"

variable {r : Realm} {i : ObjectId} {f : Flag} {old v : Datum} {reported : Bool}

theorem read_effect (ok : Reads r i f old) :
    effect (valueAt i f.key) r = some (.normal (.primitive old),r) := by
  rw [valueAt_effect,Objects.get_iff.mp ok]
  rfl

theorem attempted (ok : Probe r i f old v reported) :
    effect (attempt i f v) r = some (.normal false,r) := by
  rw [attempt,effect,Cell.embedded,
    Flow.Linear.effect_of_implements (Flow.OrdinaryAccess.set_iff (handles _) _ _ _ _ _)]
  change (Objects.set _ r.heap i f.key _ _ _).map _ = _
  rw [Objects.set_iff.mp ok.attempt]
  rfl

theorem strict_error (ok : Probe r i f old v reported) :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (strict i f v) r)
      (Flow.VM.start (.done .typeError) r) := by
  rw [Flow.Linear.trace_iff,strict,effect,Cell.embedded,
    Flow.Linear.effect_of_implements (Flow.OrdinaryAccess.strict_iff (handles _) _ _ _ _ _)]
  change (Objects.strictSet _ r.heap i f.key _ _ _).map _ = _
  rw [ok.strict]
  rfl

theorem restored (ok : Probe r i f old v reported) :
    effect (if reported then restore i f else .done ()) r = some ((),r) := by
  cases reported with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,restore,sequence,Cell.embedded,
      Flow.Linear.effect_of_implements (Flow.ObjectEffect.atomic _)]
    dsimp only [heapCell]
    rw [ok.restore rfl]
    rfl

theorem trial_effect (ok : Probe r i f old v reported) :
    effect (trial i f v) r = some (⟨old,false,old,reported,old⟩,r) := by
  rw [trial,sequence,read_effect ok.saved]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,attempted ok]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,read_effect ok.readback]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,ok.compared,restored ok]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,read_effect ok.final]
  rfl

end JsProof.Test262.RegexpFlagWrite.WriteFlow

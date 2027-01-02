import FlowClassStringFormFile
import Test262StringGetter

/-! Lookup is partial for unregistered accessors. Invoke the getter after
    prototype search with the original receiver, tick first and allocate
    any returned method in the resulting world. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringGetter.GetterFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code OutcomeCode V allocate)
open Values (Datum)

open StringScripts.StringFlow (raise tick tick_effect)
open Flow.OrdinaryAccess (get)
open Flow.Effect (Implements)

def exit : Reply → OutcomeCode V
  | .give d => .done (.normal (.primitive d))
  | .function body => (allocate {}).bind fun j => .read fun t =>
      .write {t with extra.bodies := (j,body) :: t.extra.bodies} (.done (.normal (.object j)))
  | .raise => raise

theorem exit_effect (reply h) : effect (exit reply) h = some (finish h reply) := by
  cases reply <;> rfl

def fire (table : Table) : Flow.OrdinaryAccess.Dispatcher State Empty Empty :=
  fun j _ _ => fetch (table.find? (fun p => p.1 == j)) fun pair =>
    (tick pair.2.tick).bind fun _ => exit pair.2.reply

theorem fire_effect (table j recv args h) :
    effect (fire table j recv args) h = read table j h := by
  rw [fire,read]
  cases table.find? (fun p => p.1 == j) with
  | none => rfl
  | some pair =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,fetch]
    rw [sequence,tick_effect]
    cases StringScripts.bump pair.2.tick h with
    | none => rfl
    | some t => exact exit_effect _ t

theorem tick_kept {table : Table} {j name reply recv args h out t}
    (found : table.find? (fun p => p.1 == j) = some (j,⟨some name,reply⟩))
    (ran : Runs machine (fire table j recv args) h out t) :
    t.extra.ticks = name :: h.extra.ticks :=
  tick_survives found ((fire_effect ..).symm.trans (Flow.Linear.runs_iff.mp ran))

def descriptor (table : Table) (i : ObjectId) (d : Option Descriptor) (h : World) :=
  match d with
  | some (.accessor (some j) ..) => read table j h
  | _ => some (readDescriptor (call table) h (.object i) d)

theorem descriptor_iff (table i d) :
    Implements machine (Flow.OrdinaryAccess.read (fire table) (.object i) d)
      (descriptor table i d) := by
  intro h out t
  rw [Flow.Linear.runs_iff]
  cases d with
  | none => rfl
  | some d =>
    cases d with
    | data => rfl
    | accessor getter =>
      cases getter with
      | none => rfl
      | some j => rw [Flow.OrdinaryAccess.read,fire_effect]; rfl

theorem lookup_iff (table i k) : Implements machine (get (fire table) i k (.object i) 3)
    (fun h => lookup table h i k) := by
  intro h out t
  rw [Flow.OrdinaryAccess.get,Flow.OrdinaryAccess.after_lookup (k := Flow.OrdinaryAccess.read (fire table) (.object i))
    (f := descriptor table i) i k 3 (descriptor_iff table i)]
  dsimp only [StringGetter.lookup,Option.bind_eq_bind]
  cases search h i k 3 with
  | none => rfl
  | some found =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,descriptor]
    cases found.map Found.descriptor with
    | none => rfl
    | some d =>
      cases d with
      | data => rfl
      | accessor getter => cases getter <;> rfl

def methods (table : Table) : Flow.StringPlan.Methods State :=
  {StringScripts.StringFlow.plain with conversion :=
    {StringScripts.StringFlow.methods with get := fun i k => get (fire table) i k (.object i) 3}}

theorem models (table : Table) : Flow.StringPlan.Models (methods table) (operations table) :=
  ⟨⟨lookup_iff table,StringScripts.StringFlow.models.callable,StringScripts.StringFlow.models.call⟩,
    StringScripts.StringFlow.plain_models.probe⟩

end JsProof.Test262.StringGetter.GetterFlow

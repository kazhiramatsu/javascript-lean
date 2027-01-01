import FlowClassProbeOperation
import FlowClassProjection

/-! Property checks observe the completion and then continue from
    the resulting heap. A failing write probe retains its allocation.
    The enumerable helper requires both an own descriptor and a key visit. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ArgumentProbes.ProbeFlow
open Objects DescriptorScripts
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit effect_of_implements isolate)
open Flow.Linear.Query (Reads)
open ArgumentScripts.MapFlow (Code)

open Flow.Linear.Query (Observes)
open ArgumentScripts.MapFlow (inspect inspect_effect literal literal_effect)

def matchesValue (v : V) : Expected → Code Bool
  | .fn => .done (strictEq v (.object fn))
  | .rootObject => .done (strictEq v (.object root))
  | .value s => (literal s).bind fun expected => .done (strictEq v expected)

theorem matches_effect (v expected h) :
    Reads h (matchesValue v expected) (do return strictEq v (← expected.eval)) := by
  cases expected with
  | value s => exact (literal_effect h s).map (k := strictEq v)
  | _ => rfl

def field (v : V) (slot : Slot) (expected : Expected) : Code Bool :=
  .read fun h => fetch (receiver h v) fun i =>
  (get i slot.key).bind fun
  | .normal x => .read fun t => insist (!t.extra.invalid) (matchesValue x expected)
  | _ => .done false

theorem field_effect (v slot expected h) :
    Observes h (field v slot expected) (do
      let (.normal x,t) ← read h (← receiver h v) slot.key | return false
      guard (!t.extra.invalid)
      return strictEq x (← expected.eval)) := by
  apply Observes.take
  intro i
  apply Observes.after (get_effect i slot.key h)
  intro out t
  cases out with
  | normal x =>
    apply Observes.guard
    exact fun _ => (matches_effect ..).observes
  | _ => rfl

def visibleTest (helper : Bool) (v : V) (slot : Slot) (expected : Bool) : Code Bool :=
  insist helper <| .read fun h =>
  fetch (receiver h v) fun i =>
  fetch (h.node i) fun o =>
  fetch (o.own slot.key) fun d =>
  (inspect i slot.key).bind fun seen => .done (d.enumerable == expected && seen == expected)

theorem visible_effect (helper v slot expected h) :
    Reads h (visibleTest helper v slot expected) (do
      guard helper
      let i ← receiver h v
      let o ← h.node i
      let d ← o.own slot.key
      let seen ← enumerable h i slot.key
      return d.enumerable == expected && seen == expected) := by
  apply Reads.insist
  apply Reads.fetch
  intro i
  apply Reads.fetch
  intro o
  apply Reads.fetch
  intro d
  exact (inspect_effect ..).map (k := fun seen => d.enumerable == expected && seen == expected)

def tryWrite (strict : Bool) (v : V) (slot : Slot) : Code Bool :=
  .read fun h => fetch (receiver h v) fun i =>
  (emit fun s : Store => s.allocate normalObject).bind fun j =>
  (set strict i slot (.object j)).bind fun result =>
  .read fun t => insist (!t.extra.invalid) (.done (abrupt result))

theorem try_effect (strict v slot h) :
    Observes h (tryWrite strict v slot) (do
      let i ← receiver h v
      let (j,t) := h.allocate normalObject
      let (out,u) ← put strict t i slot (.object j)
      guard (!u.extra.invalid)
      return abrupt out) := by
  apply Observes.take
  intro i
  rw [Observes,sequence,Flow.Linear.emit_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  apply Observes.after (set_effect ..)
  intro out u
  apply Observes.guard
  exact fun _ => rfl

end JsProof.Test262.ArgumentProbes.ProbeFlow

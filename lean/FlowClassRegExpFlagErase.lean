import FlowClassRegExpFlagBefore
import FlowObjectEffect

/-! Deleting a configurable accessor consumes the live incoming heap.
    The success bit and the post-operation own key are read separately.
    Every different key retains its old descriptor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlagProperty.FlagFlow
open Objects
open Values (Datum Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence closed closed_iff)
open IntrinsicOwn (Part)
open StringFlags (prototype origin)
open Flow.Linear (Confirms expectTrue fetch insist)

def property (i : ObjectId) (k : Key) : Code (Option Descriptor) := .read fun h =>
  fetch (h.node i) fun o => .done (o.own k)

theorem property_iff {i k h d t} : Runs machine (property i k) h d t ↔
    ∃ o, h.node i = some o ∧ o.own k = d ∧ h = t := by
  rw [property,Runs.read_iff]
  cases hit : h.node i with
  | none =>
    constructor
    · intro no; cases no
    rintro ⟨_,no,_⟩
    cases no
  | some o =>
    change Runs machine (.done (o.own k)) h d t ↔ _
    rw [Runs.done_iff]
    constructor
    · exact fun pair => ⟨o,rfl,pair⟩
    rintro ⟨other,eq,pair⟩
    cases eq
    exact pair

def presence (i : ObjectId) (k : Key) (expected : Bool) : Code Unit :=
  (property i k).bind fun d => expectTrue (decide (d.isSome = expected))

theorem presence_iff {i k} {h : Heap Unit} {o b t} (live : h.node i = some o) :
    Runs machine (presence i k b) h () t ↔ (o.own k).isSome = b ∧ h = t := by
  rw [presence,Runs.bind_iff]
  constructor
  · rintro ⟨d,u,read,obs⟩
    obtain ⟨owner,hit,rfl,rfl⟩ := property_iff.mp read
    cases Option.some.inj (hit.symm.trans live)
    obtain ⟨ok,eq⟩ := (Confirms.test _ _).run.mp obs
    exact ⟨of_decide_eq_true ok,eq.symm⟩
  rintro ⟨ok,rfl⟩
  exact ⟨_,_,property_iff.mpr ⟨o,live,rfl,rfl⟩,
    (Confirms.test _ _).run.mpr ⟨decide_eq_true ok,rfl⟩⟩

def remove (i : ObjectId) (k : Key) (answer left : Bool) : Code Unit :=
  (Flow.ObjectEffect.lift (fun h => Properties.delete h i k)).bind fun
  | .normal b => insist (decide (b = answer)) (presence i k left)
  | _ => .blocked "abrupt deletion"

theorem remove_result {h : Heap Unit} {i k t b left o d}
    (live : h.node i = some o) (own : o.own k = some d) (config : d.configurable = true) :
    Runs machine (remove i k b left) h () t ↔
      b = true ∧ left = false ∧ t = h.setNode i (o.erase k) := by
  obtain ⟨entry,node,absent⟩ := Properties.delete_present live own config
  rw [remove,Runs.bind_iff]
  constructor
  · rintro ⟨out,u,del,rest⟩
    have hit := (Flow.ObjectEffect.atomic _).mp del
    cases Option.some.inj (hit.symm.trans entry)
    dsimp only at rest
    cases b with
    | false => cases rest
    | true =>
      have seen := (presence_iff node).mp rest
      rw [absent] at seen
      exact ⟨rfl,seen.1.symm,seen.2.symm⟩
  rintro ⟨rfl,rfl,rfl⟩
  refine ⟨_,_,(Flow.ObjectEffect.atomic _).mpr entry,?_⟩
  exact (presence_iff node).mpr ⟨by rw [absent];rfl,rfl⟩

theorem frame {h : Heap Unit} {i k t b left o d}
    (live : h.node i = some o) (own : o.own k = some d) (config : d.configurable = true)
    (hit : Runs machine (remove i k b left) h () t) :
    t.node i = some (o.erase k) ∧ ∀ y, y ≠ k → (o.erase k).own y = o.own y := by
  rw [((remove_result live own config).mp hit).2.2]
  exact ⟨Heap.node_setNode live _,fun _ ne => o.own_erase_other ne⟩

end JsProof.Test262.RegexpFlagProperty.FlagFlow

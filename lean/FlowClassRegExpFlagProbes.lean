import FlowClassRegExpFlagTable
import FlowClassConfirm

/-! Each descriptor check performs a field read. Metadata follows the
    actual function identity obtained from the getter field. -/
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
open Flow.Linear (Confirms expectTrue)

def equal (i : ObjectId) (k : Key) (v : Objects.Value) : Code Unit :=
  closed (IntrinsicPlans.equal i k v)

theorem equal_iff {i k v h t} :
    Runs machine (equal i k v) h () t ↔ IntrinsicOwn.Reads h i k v ∧ h = t := by
  rw [equal,closed_iff (sys := IntrinsicPlans.system),IntrinsicPlans.equal_iff]

theorem getter_iff (s : Site) {v t} :
    Runs machine (read s.recordId Part.getter.key) s.result v t ↔
      v = .object s.fn ∧ s.result = t := by
  have actual := (read_iff (t := s.result)).mpr ⟨getter s,rfl⟩
  constructor
  · intro hit
    have eq := (Flow.Linear.runs_iff.mp hit).symm.trans (Flow.Linear.runs_iff.mp actual)
    cases eq
    exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact actual

def follow (id : ObjectId) (k : Objects.Value → Code Unit) : Code Unit :=
  (read id Part.getter.key).bind k

theorem follow_iff (s : Site) {k t} :
    Runs machine (follow s.recordId k) s.result () t ↔
      Runs machine (k (.object s.fn)) s.result () t := by
  rw [follow,Runs.bind_iff]
  constructor
  · rintro ⟨v,u,first,rest⟩
    obtain ⟨rfl,rfl⟩ := (getter_iff s).mp first
    exact rest
  intro rest
  exact ⟨_,_,(getter_iff s).mpr ⟨rfl,rfl⟩,rest⟩

def probeAt (id : ObjectId) (p : Probe) : Code Unit :=
  match p.field with
  | .setter => equal id Part.setter.key (.primitive p.value)
  | .enumerable => equal id Part.enumerable.key (.primitive p.value)
  | .configurable => equal id Part.configurable.key (.primitive p.value)
  | .metadata k => follow id fun
    | .object fn => equal fn k.key (.primitive p.value)
    | _ => .blocked "missing getter"
  | .getterType => follow id fun fn => .read fun h =>
    let expected := Datum.text (Assignments.ascii "function")
    match fn with
    | .object i => expectTrue ((h.node i).isSome && StringFlags.callable StringFlags.initial.heap fn
        && Harness.same p.value expected)
    | _ => .blocked "missing getter"

theorem probe_iff (s : Site) {p t} :
    Runs machine (probeAt s.recordId p) s.result () t ↔ p.Holds s ∧ s.result = t := by
  rcases p with ⟨field,v⟩
  cases field with
  | setter | configurable | enumerable => exact equal_iff
  | metadata k =>
    dsimp only [probeAt,Probe.Holds]
    rw [follow_iff s,equal_iff]
    exact ⟨fun ⟨hit,eq⟩ => ⟨⟨getter s,hit⟩,eq⟩,fun hit => ⟨hit.1.2,hit.2⟩⟩
  | getterType =>
    dsimp only [probeAt,Probe.Holds]
    rw [follow_iff s,Runs.read_iff]
    dsimp only
    rw [function,callable]
    dsimp only [Option.isSome]
    rw [Bool.true_and,Bool.true_and]
    rw [(Confirms.test _ _).run,Harness.same_iff]
    exact ⟨fun ⟨eq,a⟩ => ⟨⟨getter s,rfl,rfl,eq⟩,a.symm⟩,
      fun hit => ⟨hit.1.2.2.2,hit.2.symm⟩⟩

end JsProof.Test262.RegexpFlagProperty.FlagFlow

import FlowClassRegExpChangeQuery

/-! A symbolic source read may defer the spelling only if the selected
    getter observes the original slots. A constant data property or other
    getter cannot satisfy both of two distinct constant renderers. The two
    test functions are logical witnesses and are never called by the VM. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpRecompile.ChangeFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine Cell effect sequence fetch isolate expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts (State World getter)
open StringScripts.StringFlow (Code V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpSetSite (Literal)
open RegExpSetSite.SiteFlow (createPlan create_iff reconstruct)
open RegExpMatch.AccessFlow (check_effect checked path path_effect resolves)
open Objects.RegExpRecompile (Exit)
variable {m n t : Machine}
open RegExpDisplay (Original Render)
open RegExpConstructor (sourceKey)
open StringFlags (prototype)

def intrinsic : Option Descriptor → Bool
  | some (.accessor (some fn) ..) => decide (fn = RegExpSource.fn)
  | _ => false

def lookupSource (i : ObjectId) : Code Unit :=
  (Flow.OrdinaryAccess.lookup i sourceKey 3).bind fun hit =>
    expectTrue (intrinsic (hit.map Found.descriptor))

def requested (m : Machine) (i : ObjectId) (d : Option Descriptor) (render : Render) :=
  readDescriptor (RegExpDisplay.calls prototype RegExpSource.fn (strings m) render getter)
    m.heap (.object i) d

theorem independent {i d} (other : intrinsic d = false) (r s) :
    requested m i d r = requested m i d s := by
  rcases d with _|(_|⟨_|j,_,_,_⟩) <;> try rfl
  have ne : j ≠ RegExpSource.fn := of_decide_eq_false other
  dsimp only [requested,readDescriptor,RegExpDisplay.calls]
  rw [ite_eq_right ne,ite_eq_right ne]

theorem requested_iff {i d p} (slot : m.slots i = some p) :
    intrinsic d = true ↔
    ∀ render : Render, requested m i d render =
      (.normal (.primitive (.text (render (original p)))),m.heap) := by
  constructor
  · intro yes render
    rcases d with _|(_|⟨_|j,_,_,_⟩) <;> try cases yes
    have eq : j = RegExpSource.fn := of_decide_eq_true yes
    subst j
    have current : strings m i = some (original p) := by rw [strings,slot];rfl
    rw [requested,readDescriptor,RegExpDisplay.forwarded,RegExpDisplay.slot current]
  intro reads
  cases allowed : intrinsic d
  · have conflict := independent (m := m) (i := i) allowed (fun _ => []) (fun _ => [0])
    rw [reads,reads] at conflict
    cases conflict
  rfl

theorem source_iff {i p h} (slot : m.slots i = some p) :
    Runs machine (lookupSource i) m.heap () h ↔ ReadsSource m i (original p) ∧ h = m.heap := by
  rw [lookupSource,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,last⟩
    obtain ⟨seen,rfl⟩ := Flow.OrdinaryAccess.unchanged.mp first
    obtain ⟨native,rfl⟩ := (Confirms.test ..).run.mp last
    refine ⟨fun render => Objects.get_iff.mpr ?_,rfl⟩
    rw [Objects.get,seen]
    exact congrArg some ((requested_iff slot).mp native render)
  rintro ⟨seen,rfl⟩
  cases lookup : search m.heap i sourceKey 3 with
  | none =>
    have hit := Objects.get_iff.mp (seen (fun _ => []))
    rw [Objects.get,lookup] at hit; cases hit
  | some d =>
    refine ⟨_,_,Flow.OrdinaryAccess.unchanged.mpr ⟨lookup,rfl⟩,
      (Confirms.test ..).run.mpr ⟨(requested_iff slot).mpr ?_,rfl⟩⟩
    intro render
    have hit := Objects.get_iff.mp (seen render)
    rw [Objects.get,lookup] at hit
    exact Option.some.inj hit

end JsProof.Test262.RegExpRecompile.ChangeFlow

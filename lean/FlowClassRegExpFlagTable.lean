import FlowClassLinearClosed
import FlowIntrinsicSnapshot
import Test262RegexpFlagProbes

/-! RegExp getter discovery uses an ordinary GetOwnPropertyDescriptor
    followed by a get-field read on the newly allocated snapshot. -/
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
abbrev Code := Flow.Linear.Code (Heap Unit)

def obtainRecord (s : Site) : Code ObjectId :=
  closed (IntrinsicPlans.snapshot prototype 0 s.key)

theorem obtainRecord_iff (s : Site) {i t} :
    Runs machine (obtainRecord s) s.initial i t ↔ i = s.recordId ∧ t = s.result := by
  rw [obtainRecord,closed_iff (sys := IntrinsicPlans.system),IntrinsicPlans.snapshot_iff,
    (query s).1]
  constructor
  · intro e; cases e; exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  rfl

def read (i : ObjectId) (k : Key) : Code Objects.Value := closed (IntrinsicPlans.read i k)

theorem read_iff {i k h t v} :
    Runs machine (read i k) h v t ↔ IntrinsicOwn.Reads h i k v ∧ h = t := by
  rw [read,closed_iff (sys := IntrinsicPlans.system),IntrinsicPlans.read_iff]

def capture (s : Site) : Code (ObjectId × Objects.Value) :=
  (obtainRecord s).bind fun id =>
    (read id Part.getter.key).bind fun v => .done (id,v)

theorem capture_iff (s : Site) {out t} : Runs machine (capture s) s.initial out t ↔
    out = (s.recordId,.object s.fn) ∧ t = s.result := by
  rw [capture,Runs.bind_iff]
  constructor
  · rintro ⟨id,h,first,next⟩
    obtain ⟨rfl,rfl⟩ := (obtainRecord_iff s).mp first
    obtain ⟨v,u,hit,ret⟩ := Runs.bind_iff.mp next
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp ret
    have actual := (read_iff (t := s.result)).mpr ⟨getter s,rfl⟩
    have got := (Flow.Linear.runs_iff.mp hit).symm.trans (Flow.Linear.runs_iff.mp actual)
    cases got
    exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨_,_,(obtainRecord_iff s).mpr ⟨rfl,rfl⟩,Runs.bind_iff.mpr
    ⟨_,_,read_iff.mpr ⟨getter s,rfl⟩,.done⟩⟩

theorem snapshot_iff (s : Site) :
    Runs machine (capture s) s.initial (s.recordId,.object s.fn) s.result ↔ Snapshot s :=
  ⟨fun _ => snapshot s,fun _ => (capture_iff s).mpr ⟨rfl,rfl⟩⟩

end JsProof.Test262.RegexpFlagProperty.FlagFlow

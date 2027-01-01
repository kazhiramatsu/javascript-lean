import FlowClassTagBrand
import FlowClassLinearScope
import FlowClassArrayBuild
import Test262IsArray

/-! IsArray reads only the object brand and each proxy target slot.
    Use the same read-only search as Object.prototype.toString in an
    embedded realm with a separate table of proxy links. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IsArrayScripts.BrandFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)

abbrev Code := Flow.Linear.Code State

def heap : Flow.Linear.Cell State Realm where
  get s := s.realm
  put s h := {s with realm := h}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def examine : V → Code (Objects.Completion Bool)
  | .object i => .read fun s =>
    heap.embed (Flow.OrdinaryTag.brand (brands s) i s.realm.nodes.length)
  | _ => .done (.normal false)

theorem examined (v s) : Reads s (examine v)
    (Arrays.classify (brands s) s.realm v s.realm.nodes.length) := by
  cases v with
  | object i =>
    rw [Reads,examine,effect,Flow.Linear.Cell.embedded,show heap.get s = s.realm from rfl,
      Flow.OrdinaryTag.brand_effect,Arrays.classify]
    cases Arrays.inspect (brands s) s.realm i s.realm.nodes.length <;> rfl
  | _ => rfl

theorem examine_iff {s v r t} :
    Runs machine (examine v) s r t ↔
      Arrays.isArray (brands s) s.realm v = some (r,s.realm) ∧ s = t := by
  rw [Flow.Linear.runs_iff,examined,Arrays.isArray]
  cases Arrays.classify (brands s) s.realm v s.realm.nodes.length with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no.1)⟩
  | some c =>
    constructor
    · intro yes
      cases yes
      exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩
      cases eq
      rfl

theorem endpoint {s i r t} (ran : Runs machine (examine (.object i)) s r t) :
    s = t ∧ ∃ k o, Arrays.Targets (brands s) s.realm i k ∧ s.realm.node k = some o ∧
      Arrays.Endpoint (brands s) s.realm k r := by
  obtain ⟨hit,rfl⟩ := examine_iff.mp ran
  exact ⟨rfl,Arrays.endpoint_iff.mp (Arrays.isArray_sound hit).1⟩

theorem complete {s v r t} (valid : (brands s).Ordered s.realm) :
    Runs machine (examine v) s r t ↔ Arrays.Classifies (brands s) s.realm v r ∧ s = t := by
  rw [examine_iff,Arrays.isArray_iff valid]
  exact ⟨fun ⟨⟨ran,_⟩,same⟩ => ⟨ran,same⟩,fun ⟨ran,same⟩ => ⟨⟨ran,rfl⟩,same⟩⟩

end JsProof.Test262.IsArrayScripts.BrandFlow

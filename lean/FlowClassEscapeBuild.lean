import FlowClassEscapePublish

/-! Prototype acquisition, allocation, publication and base return
    use the same world. A returned object displaces the initial receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ArgumentEscape.EscapeFlow
open Objects DescriptorScripts
open Values (Text)
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open ArgumentScripts.MapFlow (Code)

def finish (m : Frame) (s : Text) : Code ObjectId :=
  (mark m s).bind fun _ =>
  .read fun t =>
  match (returnLocal m t).1 with
  | .normal (.object i) => .done i
  | _ => .blocked "constructor must return object"

theorem finish_iff {m s i t} :
    Runs machine (finish m s) m.heap i t ↔ Published m s t ∧ i = m.localId := by
  rw [finish,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,u,marked,done⟩
    have h : Runs machine (.done m.localId) u i t := Flow.Runs.read_iff.mp done
    cases h
    exact ⟨mark_iff.mp marked,rfl⟩
  · rintro ⟨published,rfl⟩
    exact ⟨(),t,mark_iff.mpr published,.read .done⟩

def build (strict : Bool) (s : Text) (ns : List Nat) : Code ObjectId :=
  (actuals ns).bind fun vs =>
  (reference ArgumentProbes.fn prototypeKey).bind fun p =>
  (createFrame strict p vs).bind fun m => finish m s

theorem build_iff {strict s ns h i t} :
    Runs machine (build strict s ns) h i t ↔ Built strict h s ns (.normal (.object i),t) := by
  rw [build,Flow.Linear.runs_iff,sequence,values_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [← Flow.Linear.runs_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨p,u,read,rest⟩
    obtain ⟨got,rfl⟩ := ref_iff.mp read
    rw [Flow.Linear.runs_iff,sequence,frame_effect] at rest
    obtain ⟨published,rfl⟩ := finish_iff.mp (Flow.Linear.runs_iff.mpr rest)
    exact ⟨p,t,got,published,rfl⟩
  · rintro ⟨p,u,got,published,eq⟩
    cases eq
    refine ⟨p,_,ref_iff.mpr ⟨got,rfl⟩,?_⟩
    rw [Flow.Linear.runs_iff,sequence,frame_effect]
    exact Flow.Linear.runs_iff.mp (finish_iff.mpr ⟨published,rfl⟩)

theorem escaped {strict h s ns i t} (ran : Runs machine (build strict s ns) h i t) :
    i = h.nodes.length + 1 ∧
    t.node i = some (ArgumentProbes.localObject strict (values ns)) ∧
    ∃ p o e c, t.node p = some o ∧
      o.own markerKey = some (.data (.primitive (.text s)) true e c) ∧ i ≠ p := by
  have object := build_iff.mp ran
  obtain ⟨id,own⟩ := object.escaped
  have same := Objects.Value.object.inj (Objects.Completion.normal.inj id)
  obtain ⟨p,o,e,c,node,mark,ne⟩ := object.marker
  exact ⟨same,by rw [same]; exact own,p,o,e,c,node,mark,fun eq => ne (by rw [eq])⟩

end JsProof.Test262.ArgumentEscape.EscapeFlow

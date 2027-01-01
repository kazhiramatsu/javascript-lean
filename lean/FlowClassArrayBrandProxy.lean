import FlowClassArrayBrandInput

/-! Separate allocation of the handler, the proxy and its link. A trap
    with a throwing body is still unreachable during classification. -/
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

def buildHandler : Handler → Code ObjectId
  | .empty => allocate (ordinary [])
  | .throwing name =>
    (allocate {prototype := some ArrayScripts.functionProto}).bind fun fn =>
      allocate
        {prototype := some ArrayScripts.objectProto,
         properties := [(.string (Assignments.ascii name),.fresh (.object fn))]}

def proxy (target : ObjectId) (handler : Handler) : Code ObjectId :=
  (buildHandler handler).bind fun g =>
  (allocate {}).bind fun p =>
    .read fun s => .write {s with links := (p,.live target g) :: s.links} (.done p)

theorem proxy_effect (target handler s) :
    effect (proxy target handler) s = some (createProxy s target handler) := by
  cases handler <;> rfl

theorem fresh {target handler s p t} (ran : Runs machine (proxy target handler) s p t) :
    (∃ g, link t p = .live target g) ∧ t.realm.node p = some {} ∧
      t.realm.extra.arrays = s.realm.extra.arrays := by
  rw [Flow.Linear.runs_iff,proxy_effect] at ran
  have eq := Option.some.inj ran
  have hit := created s target handler
  rw [eq] at hit
  obtain ⟨g,edge,node,arrays⟩ := hit
  exact ⟨⟨g,edge⟩,node,arrays⟩

def installProxy (target : Input) (handler : Handler) : Code ObjectId :=
  (input target).bind fun
  | .object id => proxy id handler
  | _ => .blocked "invalid proxy target"

theorem install_effect (target handler s) :
    effect (installProxy target handler) s = install s target handler := by
  rw [installProxy,install]
  apply receiving (input_effect target s)
  intro v t
  cases v with
  | object i => exact proxy_effect i handler t
  | _ => rfl

def observe (arg : Input) (expected : Objects.Completion Bool) : Code Unit :=
  (input arg).bind fun v =>
  (examine v).bind fun actual => insist (decide (actual = expected)) (.done ())

theorem observe_effect (arg expected s) :
    effect (observe arg expected) s = (test s arg expected).map receipt := by
  rw [observe,test]
  apply Flow.Linear.Gate.value (input_effect arg s)
  intro v t
  dsimp only [Arrays.isArray]
  rw [sequence,examined]
  cases Arrays.classify (brands t) t.realm v t.realm.nodes.length with
  | none => rfl
  | some answer =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    by_cases yes : answer = expected
    · rw [ite_eq_left yes,decide_eq_true yes]
      rfl
    · rw [ite_eq_right yes,decide_eq_false yes]
      rfl

theorem observed {arg expected s t} : Runs machine (observe arg expected) s () t ↔
    Observed s arg expected t :=
  (Flow.Linear.Commands.exact_run (observe_effect ..)).trans (test_iff ..)

theorem observed_steps {arg expected s t} : Runs machine (observe arg expected) s () t ↔
    ∃ v, Runs machine (input arg) s v t ∧ Runs machine (examine v) t expected t := by
  rw [observed]
  constructor
  · rintro ⟨v,eval,observed,_⟩
    exact ⟨v,by rw [Flow.Linear.runs_iff,input_effect]; exact eval,
      examine_iff.mpr ⟨observed,rfl⟩⟩
  · rintro ⟨v,eval,ran⟩
    rw [Flow.Linear.runs_iff,input_effect] at eval
    have exactHeap := (examine_iff.mp ran).1
    exact ⟨v,eval,exactHeap,(Arrays.isArray_sound exactHeap).1⟩

end JsProof.Test262.IsArrayScripts.BrandFlow

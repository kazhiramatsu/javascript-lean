import FlowClassStringGlobalPlan
import FlowClassOrdinarySet

/-! An initializer may only overwrite the declared undefined slot. The
    ordinary Set runs on the old global object with that same receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringBoundGlobal.GlobalFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open StringScripts (World getter)
open StringScripts.StringFlow (V Code fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open TopLevel (varProperty)

def commit (k : Key) (v : V) : Code Unit :=
  (Flow.OrdinaryAccess.set fire globalId k v (.object globalId) 1).bind fun out =>
    expectTrue (decide (out = .normal true))

theorem commit_iff {k v h t} : Runs machine (commit k v) h () t ↔
    Set getter h globalId k v (.object globalId) 1 (.normal true,t) := by
  rw [commit,Runs.bind_iff,Objects.set_iff,← Flow.OrdinaryAccess.set_iff fires]
  constructor
  · rintro ⟨out,u,stored,checked⟩
    obtain ⟨ok,rfl⟩ := (Confirms.test ..).run.mp checked
    rw [of_decide_eq_true ok] at stored
    exact stored
  exact fun hit => ⟨_,_,hit,(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def assign (k : Key) (v : V) : Code Unit :=
  .read fun h => fetch (h.node globalId) fun o =>
    insist (decide (o.own k = some (varProperty .undef))) (commit k v)

theorem assigned {k v h t} :
    Runs machine (assign k v) h () t ↔ place h k v = some t := by
  rw [assign,Runs.read_iff,place]
  cases node : h.node globalId with
  | none => constructor <;> intro hit <;> cases hit
  | some o =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,fetch,insist]
    by_cases found : o.own k = some (varProperty .undef)
    · rw [ite_eq_left (decide_eq_true found),commit_iff,Objects.set_iff,
        Objects.set_iff.mp (TopLevel.own_operations getter node _ found v).2]
      simp only [guard,ite_eq_left found]
      constructor <;> intro hit <;> cases hit <;> rfl
    rw [ite_eq_right (fun ok => found (of_decide_eq_true ok))]
    simp only [guard,ite_eq_right found]
    constructor <;> intro hit <;> cases hit

theorem placed_iff {strict k v h t} :
    Runs machine (assign k v) h () t ↔ Placed strict h k v t := by
  refine ⟨fun hit => placed (assigned.mp hit) strict,?_⟩
  rintro ⟨o,_,node,own,_,set,_⟩
  rw [assign,Runs.read_iff,node]
  dsimp only [fetch,insist]
  rw [ite_eq_left (decide_eq_true own),commit_iff]
  exact set

end JsProof.Test262.StringBoundGlobal.GlobalFlow

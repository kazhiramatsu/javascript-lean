import FlowClassRegExpClosureApply

/-! Complete rows include helper calls with their actual arguments. Comparisons evaluate both sides in order and keep the heap from the right-hand side. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpClosures.ClosureFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate (receiving changed)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open RegExpMatch.AccessFlow (load load_effect path path_effect resolves assign assign_effect assigned)
open RegExpCursor.CursorFlow (protect protect_effect locked_iff)
open RegExpProtocol.ProtocolFlow (observe observe_iff)
open RegExpArray.ArrayFlow (create_effect)
open RegExpIterator (functionPrototype)
open Values (Datum Text)

def normal (p : OutcomeCode V) : Code Unit := p.bind fun
  | .normal _ => .done ()
  | _ => .blocked "unhandled completion in script"

theorem normal_iff {p h t} :
    Runs machine (normal p) h () t ↔ ∃ v, Runs machine p h (.normal v) t := by
  rw [normal,Runs.bind_iff]
  constructor
  · rintro ⟨out,_,entry,endRun⟩
    cases out <;> cases endRun
    exact ⟨_,entry⟩
  rintro ⟨v,run⟩
  exact ⟨.normal v,_,run,.done⟩

def equal (lhs rhs : Term) : Code Unit :=
  (value top lhs).bind fun a => (value top rhs).bind fun b =>
    expectTrue (decide (a = b))

theorem equal_iff {lhs rhs h t} : Runs machine (equal lhs rhs) h () t ↔
    ∃ v u, term top h lhs = some (v,u) ∧ term top u rhs = some (v,t) := by
  rw [equal,Runs.bind_iff]
  constructor
  · rintro ⟨a,u,left,next⟩
    obtain ⟨b,_,right,check⟩ := Runs.bind_iff.mp next
    obtain ⟨same,rfl⟩ := (Confirms.test ..).run.mp check
    cases of_decide_eq_true same
    rw [Flow.Linear.runs_iff,value_effect] at left right
    exact ⟨a,u,left,right⟩
  rintro ⟨a,u,left,right⟩
  refine ⟨a,u,?_,Runs.bind_iff.mpr
    ⟨a,t,?_,(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩⟩
  · rw [Flow.Linear.runs_iff,value_effect,left]
  · rw [Flow.Linear.runs_iff,value_effect,right]

def row (k : RegExpProtocol.Kind) (p : CallsPlan) : Statement → ScriptCode Unit
  | .binding name init => binding name init
  | .update name b => update name b
  | .command c => heap.embed (normal (command top c))
  | .helper name a b => .read fun x => fetch (Base.id top x.heap (.named name)) fun id =>
    heap.embed (normal (invokePlan x id (args a b)))
  | .use r goal => applyPlan k p r goal
  | .equal lhs rhs => heap.embed (equal lhs rhs)

theorem receipt_iff {p : ScriptCode Unit} {x y result}
    (found : effect p x = result.map receipt) :
    Runs machine p x () y ↔ result = some y := by
  rw [Flow.Linear.runs_iff,found]
  cases result with
  | none => exact ⟨fun no => (by cases no),fun no => by cases no⟩
  | some t => exact ⟨fun ok => by cases ok; rfl,fun ok => by cases ok; rfl⟩

end JsProof.Test262.RegExpClosures.ClosureFlow

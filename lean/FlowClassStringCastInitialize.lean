import FlowClassStringCall
import Test262StringCastObject
import FlowClassConfirm

/-! Allocate conversion methods independently of storing their properties. A literal retains method identities in its registry, using a fresh object for each method. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCast.CastFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode tick tick_effect fire fires get raise)
abbrev ProgramCode := Flow.Linear.Code Frame

def heap : Flow.Linear.Cell Frame World where
  get := Frame.heap
  put x h := {x with heap := h}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def materialize : Entry → ProgramCode Descriptor
  | .datum d => .done (.fresh (.primitive d))
  | .method m =>
    (heap.embed (StringScripts.StringFlow.allocate {})).bind fun i => .read fun x =>
      .write {x with methods := (i,m) :: x.methods} (.done (.fresh (.object i)))

theorem materialize_effect (x e) : effect (materialize e) x = some (field x e) := by
  cases e <;> rfl

def fillPlan (i : ObjectId) : Fields → ProgramCode Unit
  | [] => .done ()
  | (k,e) :: rest => .read fun x =>
    fetch (x.heap.node i) fun o =>
    insist (decide (o.own k = none)) <|
      (materialize e).bind fun d => .read fun u =>
        .write {u with heap := u.heap.setNode i (o.put k d)} (fillPlan i rest)

theorem fill_effect (i fs x) :
    effect (fillPlan i fs) x = (fill i fs x).map Flow.Linear.Commands.receipt := by
  induction fs generalizing x with
  | nil => rfl
  | cons pair fs ih =>
    obtain ⟨k,e⟩ := pair
    rw [fillPlan,effect,fill]
    apply Flow.Linear.Gate.found
    intro o
    by_cases absent : o.own k = none
    case neg =>
      rw [ite_eq_right absent,decide_eq_false absent]
      rfl
    rw [ite_eq_left absent,decide_eq_true absent,insist,ite_eq_left rfl]
    rw [sequence,materialize_effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
    exact ih _

theorem filled_iff {i fs x t} :
    Runs machine (fillPlan i fs) x () t ↔ Filled i fs x t := by
  rw [Flow.Linear.runs_iff,fill_effect]
  constructor
  · intro hit
    obtain ⟨u,filledAll,eq⟩ := Assign.map_some hit
    cases eq
    exact filled filledAll
  intro all
  have done {i fs x t} (steps : Filled i fs x t) : fill i fs x = some t := by
    induction steps with
    | done => rfl
    | next node absent built _ ih =>
      rw [fill,node,Option.bind_eq_bind,Option.bind_some,ite_eq_left absent,built]
      exact ih
  rw [done all]
  rfl

def loadPlan : Initializer → ProgramCode V
  | .datum d => .done (.primitive d)
  | .object fields =>
    (heap.embed (StringScripts.StringFlow.allocate (proto 0))).bind fun i =>
    (fillPlan i fields).bind fun _ => .done (.object i)

theorem loadPlan_iff {x init v t} :
    Runs machine (loadPlan init) x v t ↔ Initialized x init v t := by
  constructor
  · intro run
    cases init with
    | datum => cases run; exact .datum
    | object fields =>
      obtain ⟨i,u,made,rest⟩ := Runs.bind_iff.mp run
      obtain ⟨_,_,built,last⟩ := Runs.bind_iff.mp rest
      cases last
      have eq := Flow.Linear.runs_iff.mp made
      change some (_,_) = some (i,u) at eq
      cases eq
      exact .object rfl (x.heap.allocate_fresh (proto 0)) (x.heap.node_allocate _) (filled_iff.mp built)
  intro init
  cases init with
  | datum => exact .done
  | object fresh _ _ filled =>
    cases fresh
    exact Runs.bind_iff.mpr ⟨_,_,Flow.Linear.runs_iff.mpr rfl,Runs.bind_iff.mpr
      ⟨_,_,filled_iff.mpr filled,.done⟩⟩

end JsProof.Test262.StringCast.CastFlow

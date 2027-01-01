import FlowClassComputedDefine
import FlowClassComputedState

/-!
Plans retain the installation queues as local results. The global
environment and heap are the only shared state. The reassembled stage
includes both, so intermediate equality covers pending fields too.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ComputedFlow
open Values Objects WithComputed
open Flow (Plan Runs)
open ClassFlow (Dispatch Reply ProgramStep)

structure Queue where
  ctor : ObjectId
  proto : ObjectId
  object : Bool
  statics : List Pending := []
  instances : List Pending := []

def Queue.stage (q : Queue) (s : State) : Stage :=
  ⟨s.global,s.heap,q.ctor,q.proto,q.object,q.statics,q.instances⟩

def Queue.ofStage (p : Stage) : Queue :=
  ⟨p.ctor,p.proto,p.object,p.statics,p.instances⟩

def world (p : Stage) : State := ⟨p.global,p.heap⟩

theorem unpack (p : Stage) : (Queue.ofStage p).stage (world p) = p := rfl

variable {s t : State} {q y : Queue} {item : Item} {key : Key}

theorem stage_eq : q.stage s = y.stage t ↔ q = y ∧ s = t := by
  constructor
  · intro eq
    exact ⟨congrArg Queue.ofStage eq,congrArg world eq⟩
  · rintro ⟨rfl,rfl⟩; rfl

def keep (q : Queue) (op : ProgramStep Unit) : ScriptStep Queue :=
  (onHeap op).bind (fun _ => .done q)

def stamp (g : Global) (p : Stage) : Stage := {p with global := g}

theorem keep_iff (prior : Global) (op : ProgramStep Unit) (f : Store → Option Store)
    (ok : ∀ {h final}, Runs ClassFlow.machine op h () final ↔ f h = some final) :
    Runs machine (keep q op) s y t ↔
      (do let h ← f s.heap; return q.stage ⟨prior,h⟩).map (stamp s.global) = some (y.stage t) := by
  rw [keep,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,ran,last⟩
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp last
    obtain ⟨done,same⟩ := on_heap.mp ran
    rw [ok.mp done]
    exact congrArg some (stage_eq.mpr
      ⟨rfl,congrArg (fun g => State.mk g u.heap) same⟩)
  · cases eq : f s.heap with
    | none => intro bad; cases bad
    | some h =>
      intro same
      have shape : q.stage ⟨s.global,h⟩ = y.stage t := Option.some.inj same
      obtain ⟨rfl,rfl⟩ := stage_eq.mp shape
      exact ⟨(),⟨s.global,h⟩,on_heap.mpr ⟨ok.mpr eq,rfl⟩,.done⟩

def installItem (q : Queue) (item : Item) (key : Key) : ScriptStep Queue :=
  let target := if item.isStatic then q.ctor else q.proto
  match item.definition with
  | .function kind value =>
    keep q (method q.ctor target key kind (constantBody value) q.object)
  | .capture param =>
    keep q (method q.ctor target key (.setter param) captureBody q.object)
  | .field value =>
    let entry : Pending := ⟨key,value⟩
    if q.object then keep q (field q.ctor q.ctor entry)
    else if item.isStatic then .done {q with statics := q.statics ++ [entry]}
    else .done {q with instances := q.instances ++ [entry]}

theorem install_item (prior : Global) :
    Runs machine (installItem q item key) s y t ↔
      ((q.stage ⟨prior,s.heap⟩).add item key).map (stamp s.global) = some (y.stage t) := by
  let target := if item.isStatic then q.ctor else q.proto
  dsimp only [installItem,Stage.add,Queue.stage]
  cases item.definition with
  | function kind value =>
    exact keep_iff prior (method q.ctor target key kind (constantBody value) q.object)
      (fun h => putMethod h q.ctor target key kind (constantBody value) q.object)
      (fun {_ _} => method_iff)
  | capture param =>
    exact keep_iff prior (method q.ctor target key (.setter param) captureBody q.object)
      (fun h => putMethod h q.ctor target key (.setter param) captureBody q.object)
      (fun {_ _} => method_iff)
  | field value =>
    dsimp only
    by_cases object : q.object = true
    · rw [ite_eq_left object,ite_eq_left object]
      exact keep_iff prior (field q.ctor q.ctor ⟨key,value⟩)
        (fun h => putField h q.ctor q.ctor ⟨key,value⟩) (fun {_ _} => field_iff)
    · rw [ite_eq_right object,ite_eq_right object]
      by_cases static : item.isStatic = true
      · rw [ite_eq_left static,ite_eq_left static,Runs.done_iff,Option.map_some,Option.some.injEq]
        exact stage_eq.symm
      · rw [ite_eq_right static,ite_eq_right static,Runs.done_iff,Option.map_some,Option.some.injEq]
        exact stage_eq.symm

def element (q : Queue) (item : Item) : ScriptStep Queue :=
  (evaluate item.key).bind fun v => requireSome (keyOf v) (installItem q item)

theorem element_iff :
    Runs machine (element q item) s y t ↔
      (q.stage s).step item = some (y.stage t) := by
  rw [element,computed_key,Stage.step]
  constructor
  · rintro ⟨v,g,key,eval,converted,run⟩
    change item.key.eval (q.stage s).global = some (v,g) at eval
    rw [eval]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [converted]
    have i : ((q.stage s).add item key).map (stamp g) = some (y.stage t) :=
      (install_item s.global).mp run
    exact (ClassFlow.map_result _ _ _).mp i
  · cases eval : item.key.eval (q.stage s).global with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨v,g⟩ := pair
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases key : keyOf v with
      | none => intro bad; cases bad
      | some k =>
        intro ok
        refine ⟨v,g,k,eval,key,(install_item s.global).mpr ?_⟩
        exact (ClassFlow.map_result _ _ _).mpr ok

end JsProof.Test262.Classes.ComputedFlow

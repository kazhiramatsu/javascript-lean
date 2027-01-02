import FlowEvalCellsLookup
import FlowEvalGlobalInstall
import Test262EvalCellsDispatch

/-!
Preflight and binding creation are separate actions. Only a successful
declaration check may reach the function allocation and the dispatch to
the global object, private eval frame or caller frame. A function's prototype
and body are installed in the same world used for later calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalCellsComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Objects.Compound
open EvalCells (Store Memory Location Cell Scope Heap localId localFrame evalId top root context)
open EvalPreflight (Destination)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
variable {s t u : Store} {caller strict direct : Bool} {x : String} {v : V}
  {loc : Location} {h : Heap} {chain : Scope} {r : Env.Record}
open EvalCells (FunctionBody)
variable {f : Option FunctionBody} {d : Destination}


open GeneratorMeta (fn link hidden functionProto objectProto)
open GeneratorMetaComposition (fresh_eq)
open AnnexEvalComposition (functions)

def gate (localCall direct strict : Bool) (x : String) (f : Option FunctionBody) :
    Code Store EvalPreflight.Verdict :=
  .read fun s => (isolate ({globalObj := s.script.globals,outer := []} : EvalPreflight.State)
    (EvalPreflightComposition.gate {inFunction := localCall} direct strict
      ⟨false,[EvalCells.code x f]⟩)).bind fun result => .done result.1

theorem gate_eq (localCall direct strict : Bool) (x : String) (f : Option FunctionBody)
    (s : Store) : effect (gate localCall direct strict x f) s =
      some (EvalCells.gate localCall direct strict s x f,s) := by
  rw [gate,effect,sequence,isolate_eq,EvalPreflightComposition.gate_eq];rfl

def allocate (x : String) (arity : Nat) : Code GeneratorMeta.World Nat :=
  .read fun world =>
    (GeneratorMetaComposition.fresh .plain {prototype := some objectProto, properties :=
      [hidden "constructor" (.object (world.heap.nodes.length+1)) true]}).bind fun p =>
        GeneratorMetaComposition.fresh .ordinary (fn functionProto x arity [link p true])

def create (x : String) (b : FunctionBody) : Code Store V :=
  (script.lift id (functions.lift id (allocate x b.arity))).bind fun i =>
    match b with
    | .constant n => .read fun s =>
      .write {s with script := {s.script with returns := (i,.number n)::s.script.returns}}
        (.done (.object i))
    | _ => .done (.object i)

theorem create_eq (x : String) (b : FunctionBody) (s : Store) :
    effect (create x b) s = some (EvalCells.function s x b) := by
  rw [create,sequence,lift_eq,lift_eq,allocate,effect,sequence,fresh_eq]
  cases b <;> rfl

theorem created {b} (run : Trace (create x b) s v t) :
    v = .object (s.script.functions.heap.nodes.length+1) ∧
      t.script.functions.heap.nodes.length = s.script.functions.heap.nodes.length+2 ∧
      t.memory = s.memory ∧ t.script.globals = s.script.globals := by
  rw [Trace,trace_iff,create_eq] at run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj run)
  dsimp only [EvalCells.function,GeneratorMeta.World.fresh,Objects.Heap.allocate]
  rw [List.length_append,List.length_append,List.length_append]
  exact ⟨rfl,rfl,rfl,rfl⟩

def initialBinding (d : Destination) (x : String) (value : Option V) : Code Store Unit :=
  match d with
  | .caller => bindCell localId x value
  | .privateEval => bindCell evalId x value
  | .global =>
    script.lift id (match value with
      | none => EvalGlobalComposition.declare x true
      | some v => EvalGlobalComposition.publish x v)

theorem initialBinding_eq (d : Destination) (x : String) (value : Option V) (s : Store) :
    store (initialBinding d x value) s = EvalCells.initialBinding d s x value := by
  cases d with
  | caller | privateEval => exact bindCell_eq ..
  | global =>
    cases value with
    | none =>
      rw [initialBinding,lift_store,EvalCells.initialBinding,EvalGlobalComposition.declare_eq]
      change (EvalGlobal.declare s.script x true).map _ = _
      cases EvalGlobal.declare s.script x true <;> rfl
    | some v =>
      rw [initialBinding,lift_store,EvalCells.initialBinding,EvalGlobalComposition.publish_eq]
      change (EvalGlobal.publish x s.script v).map _ = _
      cases EvalGlobal.publish x s.script v <;> rfl

def instantiate (d : Destination) (x : String) (f : Option FunctionBody) : Code Store Unit :=
  match f with
  | none => initialBinding d x none
  | some b => (create x b).bind fun v => initialBinding d x (some v)

theorem instantiate_eq (d : Destination) (x : String) (f : Option FunctionBody) (s : Store) :
    store (instantiate d x f) s = EvalCells.instantiate d s x f := by
  cases f with
  | none => exact initialBinding_eq ..
  | some b =>
    rw [instantiate,store_bind,create_eq]
    exact initialBinding_eq ..

theorem global_frame (hit : Trace (instantiate .global x f) s () t) :
    t.memory = s.memory :=
  EvalCells.global_frame ((instantiate_eq ..).symm.trans (store_trace.mp hit))

theorem private_globals (hit : Trace (instantiate .privateEval x f) s () t) :
    t.script.globals = s.script.globals ∧ ∀ i name, i ≠ evalId →
      EvalCells.fetch ⟨i,name⟩ t.memory = EvalCells.fetch ⟨i,name⟩ s.memory :=
  EvalCells.private_globals ((instantiate_eq ..).symm.trans (store_trace.mp hit))

def writeVar (d : Destination) (x : String) (v : V) : Code Store Unit :=
  match d with
  | .global => publish x v
  | .caller => memory.lift id (assign ⟨localId,x⟩ v)
  | .privateEval => memory.lift id (assign ⟨evalId,x⟩ v)

theorem writeVar_eq (d : Destination) (x : String) (v : V) (s : Store) :
    store (writeVar d x v) s = EvalCells.writeVar s d x v := by
  cases d with
  | global => exact publish_eq ..
  | caller | privateEval =>
    rw [writeVar,lift_store,assign_eq,EvalCells.writeVar]
    dsimp only [memory,projection]
    cases EvalCells.assign _ v s.memory <;> rfl

theorem private_assignment (hit : Trace (writeVar .privateEval x v) s () t) :
    t.script = s.script ∧ ∀ i name, i ≠ evalId →
      EvalCells.fetch ⟨i,name⟩ t.memory = EvalCells.fetch ⟨i,name⟩ s.memory :=
  EvalCells.private_assignment ((writeVar_eq ..).symm.trans (store_trace.mp hit))

end JsProof.Test262.EvalCellsComposition

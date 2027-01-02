import FlowFunctionNewCreate

/-!
A prototype assignment precedes [[Construct]]. Declarations allocate
the factory before the field write. Expressions allocate it later.
The two orders produce the same receiver and the same last heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNewComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Calls Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionNew (Form Store Reading Mode string)
variable {S : Type} {h t u : Heap S} {call : Calls S} {i j : ObjectId}
  {x y : V} {mode : Mode} {p : FunctionNew.Program}

open FunctionNew (start prepared born factory)
open EvalBaseComposition (construct construct_iff)

def emptyBody : EvalBaseComposition.Compiled Unit := fun _ => .done (.normal .undef)

theorem empty_modeled : EvalBaseComposition.Models FunctionNew.noop emptyBody := fun _ _ => rfl

def spawn (call : Calls Unit) (target : ObjectId) (proto : V) : Code Store ObjectId :=
  (put call target (key "prototype") proto 1).bind fun _ =>
    (construct call emptyBody 0 target 1).bind fun
    | .normal (.object i) => .done i
    | _ => .blocked "expected receiver"

theorem spawn_iff {call : Calls Unit} {h t : Store} :
    Trace (spawn call i x) h j t ↔
    ∃ u, Objects.Set call h i (key "prototype") x (.object i) 1 (.normal true,u) ∧
      FunctionNew.Base.Constructed call FunctionNew.noop 0 i 1 u (.normal (.object j),t) := by
  rw [spawn,then_iff]
  apply exists_congr
  intro u
  apply and_congr put_iff
  constructor
  · intro ran
    obtain ⟨c,w,made,ok⟩ := bind_iff.mp ran
    cases c with
    | normal v =>
      cases v with
      | object id =>
        obtain ⟨rfl,rfl⟩ := done_iff.mp ok
        exact (construct_iff empty_modeled).mp made
      | _ => cases Flow.VM.execution_iff.mp ok
    | _ => cases Flow.VM.execution_iff.mp ok
  · exact fun hit => bind_iff.mpr
      ⟨_,_,(construct_iff empty_modeled).mpr hit,done_iff.mpr ⟨rfl,rfl⟩⟩

def field (call : Calls Unit) (form : Form) (x : V) : Code Store ObjectId :=
  (ordinary "__PROTO" 0).bind fun proto =>
    let set := put call proto (key "type") x 3
    let allocate := ordinary "__FACTORY" 0
    match form with
    | .declaration => allocate.bind fun id =>
      set.bind fun _ => spawn call id (.object proto)
    | .expression => set.bind fun _ =>
      allocate.bind fun id => spawn call id (.object proto)

theorem allocated (call form x) : Trace (field call form x) start 8 (born form x) := by
  have typed := put_iff.mpr (FunctionNew.type_written call form x)
  obtain ⟨linked,created,_⟩ := FunctionNew.use_function call form x
  have built := spawn_iff.mpr ⟨_,linked,created⟩
  have proto : Trace (ordinary "__PROTO" 0) start 5 (prepared "__PROTO") :=
    ordinary_iff.mpr rfl
  cases form with
  | declaration =>
    exact bind_iff.mpr ⟨_,_,proto,bind_iff.mpr ⟨7,_,ordinary_iff.mpr rfl,
      then_iff.mpr ⟨_,typed,built⟩⟩⟩
  | expression =>
    exact bind_iff.mpr ⟨_,_,proto,then_iff.mpr ⟨_,typed,
      bind_iff.mpr ⟨7,_,ordinary_iff.mpr rfl,built⟩⟩⟩

theorem order {call : Calls Unit} {t : Store} :
    Trace (field call .declaration x) start i t ↔ Trace (field call .expression x) start i t := by
  constructor
  · intro hit
    obtain ⟨rfl,rfl⟩ := unique (allocated ..) hit
    exact allocated ..
  · intro hit
    obtain ⟨rfl,rfl⟩ := unique (allocated ..) hit
    exact allocated ..

theorem lineage {call : Calls Unit} {form} {t : Store}
    (ran : Trace (field call form x) start i t) :
    Trace (contains i 5) t true t ∧ Trace (read call i (key "type") 2) t x t ∧
    FunctionNew.requireCall [1,2,3,5,7] i t = (.typeError,t) := by
  obtain ⟨rfl,rfl⟩ := unique (allocated ..) ran
  obtain ⟨_,_,_,parent,get⟩ := FunctionNew.use_function call form x
  exact ⟨trace_iff.mpr (by rw [contains_eq,parent];rfl),read_iff.mpr get,
    (FunctionNew.not_callable form x).2.2⟩

end JsProof.Test262.FunctionNewComposition

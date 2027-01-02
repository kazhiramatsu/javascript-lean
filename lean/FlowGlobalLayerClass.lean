import FlowGlobalLayerControl

/-!
Class evaluation first makes the mutual links between the ordinary
prototype and the constructor. The private class name has its own
immutable binding. Publishing that constructor into a mutable outer
binding is a separate action.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalLayerComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key ObjectId Heap)
open Objects.TopLevel (Env find)
open Directive (key number)
open GlobalLayer (V Body room pending installed entry beforeA afterA beforeB afterB beforeC finish a b c)
variable {e t u : Env} {k : Key} {v : V} {w strict nested : Bool} {mode : Option Bool}
  {act : Body} {p : Script} {h g : Store}

open EvalBaseComposition (fresh fresh_eq)
open GlobalLayer (initial create classValue ctor ClassBorn)

def build : Code Store ObjectId :=
  .read fun h =>
    (fresh (FunctionNew.ordinaryPrototype (h.nodes.length+1))).bind fun i =>
      fresh (GeneratorMeta.fn 1 "test262class" 0 [GeneratorMeta.link i false])

theorem build_eq (o : Object) : effect build (initial o) = some (create o) := rfl

def innerName (value : V) : Code Env V :=
  (fill c value).bind fun _ => load true c

theorem inner_ready (e : Env) :
    effect (innerName classValue) (pending e c false) =
      some (classValue,installed (pending e c false) c false classValue) ∧
    ∀ v, Trace (write true c v) (installed (pending e c false) c false classValue)
      .typeError (installed (pending e c false) c false classValue) := by
  constructor
  · rw [innerName,resume,fill_eq]
    have ok : (pending e c false).initialize c classValue =
        some (installed (pending e c false) c false classValue) := Objects.TopLevel.initialize_head ..
    rw [ok]; exact load_eq (Objects.TopLevel.read_head ..)
  · intro x
    rw [Trace,trace_iff,write_eq,GlobalLayer.blocked]

def born : Code Env (V × Store) :=
  .read fun e =>
    (isolate (initial e.target) build).bind fun pair =>
      (isolate (pending e c false) (innerName (.object pair.1))).bind fun result =>
        .done (result.1,pair.2)

theorem born_eq (e) :
    effect born e = some ((classValue,(create e.target).2),e) := by
  rw [born,effect,sequence,isolate_eq,build_eq]
  change effect ((isolate (pending e c false) (innerName classValue)).bind
    (fun result => Flow.Plan.done (result.1,(create e.target).2))) e = _
  rw [sequence,isolate_eq,(inner_ready e).1];rfl

theorem born_iff :
    Trace born e (v,h) t ↔
      v = classValue ∧ h = (create e.target).2 ∧ t = e ∧ ClassBorn e := by
  rw [Trace,trace_iff,born_eq,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq]
  exact ⟨fun a => ⟨a.1.1.symm,a.1.2.symm,a.2.symm,GlobalLayer.created e⟩,
    fun a => ⟨⟨a.1.symm,a.2.1.symm⟩,a.2.2.1.symm⟩⟩

end JsProof.Test262.GlobalLayerComposition

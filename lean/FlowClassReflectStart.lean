import FlowClassReflectKey

/-! Dispatch separates validation, property key coercion, descriptor
    conversion and the internal method. Conversion or dispatch hooks
    can contain requests and can write to the shared heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Flow.Reflected
open Objects (Heap Key ObjectId SymbolId Calls Outcome)
open Objects.Reflection (Action Method Ops)
open Effect (Implements)
open ObjectEffect (Code next chain)
open OrdinaryAccess (Dispatcher Dispatches)
variable {S Q R : Type} {sys : System (Heap S) Q R}

structure Methods (S Q R : Type) where
  convert : Coercion.Methods S Q R
  invoke : Dispatcher S Q R
  dispatch : ObjectId → Action → Code S Q R Objects.Value

structure Models (sys : System (Heap S) Q R) (m : Methods S Q R) (ops : Ops S) : Prop where
  convert : Coercion.Models sys m.convert ops.conversion
  invoke : Dispatches sys m.invoke ops.attributes.call
  dispatch : ∀ id a, Implements sys (m.dispatch id a) (fun h => ops.dispatch h id a)

def beginCall (ops : Ops S) (m : Methods S Q R) (id : ObjectId) :
    Objects.Reflection.Plan → Code S Q R Objects.Value
  | .plain a => m.dispatch id a
  | .keyed v build =>
    next (key m.convert ops.toPrimitive ops.render v) fun k =>
      m.dispatch id (build k)
  | .define v attrs =>
    next (key m.convert ops.toPrimitive ops.render v) fun k =>
    next (fields ops.attributes m.invoke attrs) fun d =>
      m.dispatch id (.define k d)

variable {ops : Ops S} {m : Methods S Q R}

theorem begin_iff (ok : Models sys m ops) (id task) :
    Implements sys (beginCall ops m id task) (fun h => ops.beginCall h id task) := by
  cases task with
  | plain a => exact ok.dispatch id a
  | keyed v build =>
    exact chain (key_iff ok.convert ops.toPrimitive ops.render v) (fun k => ok.dispatch id (build k))
  | define v attrs =>
    exact chain (key_iff ok.convert ops.toPrimitive ops.render v) (fun k =>
      chain (fields_iff ok.invoke attrs) (fun d => ok.dispatch id (.define k d)))

def run (ops : Ops S) (m : Methods S Q R) (method : Method) (target : Objects.Value)
    (args : List Objects.Value) : Code S Q R Objects.Value :=
  match target with
  | .object id => beginCall ops m id (Objects.Reflection.plan id (Objects.Reflection.input args) method)
  | _ => .done .typeError

theorem run_iff (ok : Models sys m ops) (method target args) :
    Implements sys (run ops m method target args)
      (fun h => Objects.Reflection.run ops h method target args) := by
  cases target with
  | object i => exact begin_iff ok i _
  | _ => exact Implements.done _

theorem executes (ok : Models sys m ops) {s method target args out t} :
    Runs sys (run ops m method target args) s out t ↔
      Objects.Reflection.Executes ops s method target args (out,t) :=
  (run_iff ok method target args).trans Objects.Reflection.run_iff

theorem trace (e : Expansion (Heap S) Q R) (ok : Models (plain e) m ops)
    {s method target args out t} :
    VM.Trace e (VM.start (run ops m method target args) s) (VM.start (.done out) t) ↔
      Objects.Reflection.Executes ops s method target args (out,t) :=
  VM.execution_iff.trans (executes ok)

theorem bad_target (ops : Ops S) (m : Methods S Q R) (s method args)
    {target : Objects.Value} (bad : ∀ i, target ≠ .object i) :
    Runs sys (run ops m method target args) s .typeError s := by
  cases target with
  | object i => exact False.elim (bad i rfl)
  | _ => exact .done

theorem key_first (ok : Models sys m ops) {v i s e t}
    (failed : Runs sys (key m.convert ops.toPrimitive ops.render v) s (.throwValue e) t)
    (attrs : Objects.Value) :
    Runs sys (run ops m .define (.object i) [v,attrs]) s (.throwValue e) t :=
  (run_iff ok ..).mpr (Objects.Reflection.key_before_descriptor
    (Objects.Conversion.StringKey.run_iff.mp ((key_iff ok.convert ..).mp failed)) attrs)

end JsProof.Flow.Reflected

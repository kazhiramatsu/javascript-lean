import FlowCallerPolicyRead

/-!
The target is callable and the source has no positional arguments.
Apply receives undefined, while bind captures its receiver at creation.
A continuation can inspect the target, this value and argument list
before body entry. Its result and effects propagate through all forms.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallerPolicyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open GeneratorMeta (V key str num)
open Values (Text)
open Objects (Object ObjectId Heap Calls)
open FunctionAccess (Store Log property receiver readEvent)
open CallerPolicy (Policy Answer Mode Kind Form Via Arg Stack Site SourceKind End
  ordinary localStrict memory opOf getter Access Reads Execution plainResult activeResult)
open StrictCallerComposition (Reply Action)
variable {h t : Store} {pol : Policy} {form : Form} {start log : Log}
  {m : Mode} {p : CallerPolicy.Program} {out : End} {reply : Reply}

abbrev Invocation := ObjectId → V → List V → Action

def target (op : CallerPolicy.Way) (f : ObjectId) (self : V) (k : Invocation) : Action :=
  match op with
  | .call => k f self []
  | .apply => .read fun s =>
    fetch (Objects.FunctionDispatch.collect (fun _ _ => none) s (.apply (.primitive .undef)))
      fun (r,t) => .write t <| match r with
        | .normal args => k f self args
        | .typeError => .done .typeError
        | .throwValue e => .done (.throwValue e)
  | .bind =>
    let b : Objects.BoundForward.Binding := ⟨f,self,[]⟩
    k b.target b.receiver (b.args ++ [])

def enter (v : Via) (f : ObjectId) (k : Invocation) : Action :=
  match v with
  | .dispatch op a => target op f a.raw k
  | _ => k f (.primitive .undef) []

def invoke (k : Invocation) : Objects.FunctionDispatch.Invoke Log :=
  fun s f self args => effect (k f self args) s

theorem enter_eq (v f k h) :
    effect (enter v f k) h = v.enter (invoke k) h f := by
  cases v with
  | dispatch op a => cases op <;> rfl
  | _ => rfl

def relay (v : Via) (f : ObjectId) (strict : Bool) (k : Invocation) : Action :=
  enter v f fun id self args =>
    (Flow.CallbackReceiver.bind (fun _ _ => none) 9 strict self).bind fun arg => k id arg args

theorem relay_eq (v f strict k h) :
    effect (relay v f strict k) h = effect (k f (v.actual.bound strict) []) h := by
  rw [relay,enter_eq,CallerPolicy.entered,invoke,sequence,
    Flow.CallbackReceiver.bind_eq,CallerPolicy.this_argument]
  rfl

theorem relay_iff {v f strict k} :
    Trace (relay v f strict k) h reply t ↔ Trace (k f (v.actual.bound strict) []) h reply t := by
  rw [Trace,trace_iff,relay_eq,Trace,trace_iff]

end JsProof.Test262.CallerPolicyComposition

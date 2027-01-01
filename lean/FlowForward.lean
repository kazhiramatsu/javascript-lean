import FlowCallback
import FlowBind
import FlowInstance
import FlowErrors
import FlowObjectMethods
import FlowForwardProgram

/-! Source programs and the Test262 interpreter share the forwarding
algorithm. A call, including a call through a borrowed method, always
goes through the machine's permission check. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

def Forward.reads (m : Module) : Forward.Reads World Request :=
  ⟨Act.readAt m,Callback.convert⟩

def Forward.active (m : Module) : Forward.Hooks World Request where
  enabled := fun s i => (Module.callableIn m s.heap i).isSome
  provide := provide (reads m) none
  invoke := fun i arg args => .send (.invoke i arg args)

def Module.Native.execute (m : Module) (op : Native) (receiver : Val) (args : List Val) :
    Action Val :=
  match op with
  | .array method => Callback.execute m method receiver args
  | .functionProto => Act.pure .undef
  | .isError => .read fun s => Act.pure (flag (Errors.tagged s.heap (args.headD .undef)))
  | .errorString => Errors.display m receiver
  | .objectString => ObjectMethods.stringify m receiver
  | .objectValue => ObjectMethods.valueOf receiver
  | .error k => Errors.construct m k (errorId m k) args
  | .hasInstance => Instance.ordinary m receiver (args.headD .undef)
  | .bind => Binding.run m (args.headD .undef) args.tail receiver
  | .call => Forward.run (Forward.active m) (args.headD .undef) (.call args.tail) receiver
  | .apply => Forward.applyWith (Forward.active m) .function receiver
      (args.headD .undef) (args.tail.headD .undef)

def Forward.reflect (m : Module) (args : List Val) : Action Val :=
  applyWith (active m) .reflect (args.headD .undef) (args.tail.headD .undef)
    (args.tail.tail.headD .undef)

end JsProof.Flow

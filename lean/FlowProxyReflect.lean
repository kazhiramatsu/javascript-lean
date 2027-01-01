import FlowObject
import FlowProxySet
import FlowProxyCreate

/-!
The Reflect operations use the same internal methods as references.
Test the target before converting a key. For get and set, a supplied
undefined is an explicit receiver and must not default to the target.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Proxy
open Act (bind pure)

/-- Normal dispatch still applies to a real proxy over an error.
Only a lookup that actually reaches an omitted field is blocked. -/
def surface (i : Nat) (k : Key) (next : Action Val) : Action Val :=
  .read fun s =>
    if diagnostics s.heap i k then .blocked "error diagnostic" else next

def perform (m : Module) (i : Nat) : Intercept → Action Val
  | .read k recv => surface i k (read m i k recv)
  | .write k v recv strict => surface i k (write m i k v recv strict)
  | .remove k strict => remove m i k strict
  | .receiver k v strict => receiver m i k v strict
  | .prototype => prototype m i
  | .setPrototype p strict => setPrototype m i p strict
  | .extensible => extensible m i
  | .prevent strict => prevent m i strict
  | .has k => surface i k (has m i k)

def reflect (m : Module) (method : ReflectMethod) (args : List Val) : Action Val :=
  match args.headD .undef with
  | .object i =>
    let y := args.tail.headD .undef
    let target : Val := .object i
    let extra := args.tail.tail
    match method with
    | .read => bind (Act.toKey m y) fun k => read m i k (extra.headD target)
    | .write => bind (Act.toKey m y) fun k =>
      write m i k (extra.headD .undef) (extra.tail.headD target) false
    | .has => bind (Act.toKey m y) (has m i)
    | .remove => bind (Act.toKey m y) fun k => remove m i k false
    | .keys => bind (keys m i) (keyArray m)
    | .own => bind (Act.toKey m y) fun k => bind (own m i k) Defs.reify
    | .define => bind (Act.toKey m y) fun k =>
      bind (Defs.toFields m (extra.headD .undef)) fun d =>
        bind (define m i k d) fun b => pure (flag b)
    | .getProto => prototype m i
    | .setProto =>
      match Objects.Prototypes.decode y with
      | none => Act.stop .typeError
      | some p => setPrototype m i p false
    | .extensible => extensible m i
    | .preventExtensions => prevent m i false
  | _ => Act.stop .typeError

end JsProof.Flow.Proxy

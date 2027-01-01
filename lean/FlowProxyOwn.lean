import FlowDescriptorInput
import ObjectIntegrityProxy

/-! Proxy GetOwnProperty obtains the target descriptor and extensibility
before descriptor conversion. Conversion can run a getter and change the
very property being checked. The snapshot records only the observed key. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Proxy
open Objects (Object Descriptor)

def snapshot (k : Key) (d : Option Descriptor) (flexible : Bool) : Object :=
  {properties := d.toList.map (fun v => (k,v)),extensible := flexible}

def visible (m : Module) (i : Nat) (k : Key) : Bool :=
  !((i = 0 && Act.intrinsic k) || (i = Module.arrayProto m && Act.arrayIntrinsic k))

/-- The static registry stores immutable metadata outside the ordinary
object. This includes the descriptors checked after a proxy trap.
Intrinsic prototypes can have other unrepresented keys. -/
def registeredOwn (m : Module) (k : Key) (i : Nat) (fn : Callable) : Action (Option Descriptor) :=
  if k = key "length" then Act.pure (some (.data (num fn.arity) false false true))
  else if k = key "name" then
    match fn.functionName with
    | some name => Act.pure (some (.data (text name) false false true))
    | none => .blocked "unknown function name"
  else if i = Module.functionProto m then
    if k = hasInstanceKey then Act.pure (Act.functionDefault m k)
    else .blocked "intrinsic function prototype"
  else onNode i fun _ o => Act.pure (o.own k)

def ownDirect (m : Module) (k : Key) (i : Nat) : Action (Option Descriptor) :=
  if visible m i k then
    match Module.callableAt m i with
    | some fn => registeredOwn m k i fn
    | none => .read fun s =>
      match errorAt s.heap i with
      | some _ =>
        if diagnostics s.heap i k then .blocked "error diagnostic"
        else onNode i fun _ o => Act.pure (o.own k)
      | none => Transfer.inspect m i (·.own k)
  else if i = 0 then
    match Module.objectMethod m k with
    | some f => Act.pure (some (.data (.object f) true false true))
    | none => .blocked "intrinsic property"
  else .blocked "intrinsic property"

def missing (target : Nat) : Option Descriptor → Action (Option Descriptor)
  | none => Act.pure none
  | some d =>
    if !d.configurable then Act.stop .typeError
    else Act.bind (openCheck target) fun ok => validated ok none

def checkOwn (m : Module) (target : Nat) (k : Key) (fields : Nat)
    (current : Option Descriptor) : Action (Option Descriptor) :=
  Act.bind (openCheck target) fun flexible =>
  Act.bind (Defs.toFields m (.object fields)) fun d =>
    let result := some d.complete
    validated (Objects.Proxies.honorsOwn (snapshot k current flexible) k result) result

def ownStep (m : Module) (k : Key) (next : Nat → Action (Option Descriptor))
    (f handler target : Nat) : Action (Option Descriptor) :=
  Act.bind (trap f handler target [keyValue k]) fun
    | .primitive .undef => Act.bind (next target) (missing target)
    | .object fields => Act.bind (next target) (checkOwn m target k fields)
    | _ => Act.stop .typeError

def ownFrom (m : Module) (k : Key) : Nat → Nat → Action (Option Descriptor)
  | 0,_ => .blocked "invalid proxy descriptor chain"
  | n+1,i =>
    through m i (key "getOwnPropertyDescriptor") (ownDirect m k)
      (ownStep m k (ownFrom m k n))

def own (m : Module) (i : Nat) (k : Key) : Action (Option Descriptor) :=
  ownFrom m k (i+1) i

def read (m : Module) (i : Nat) (k : Key) (receiver : Val) : Action Val :=
  through m i (key "get") (fun base => Act.superReadAt m receiver base k)
    fun f handler target =>
      Act.bind (trap f handler target [keyValue k,receiver]) fun v =>
      Act.bind (own m target k) fun d => validated (Objects.Proxies.honorsRead v d) v

/-- Both a false HasProperty trap and a successful Delete trap can hide
a key only if it is absent, or configurable on an extensible object. -/
def mayHide (m : Module) (target : Nat) (k : Key) : Action Unit :=
  Act.bind (own m target k) fun d =>
    Act.bind (missing target d) fun _ => Act.pure ()

def hasDirect (m : Module) (k : Key) (i : Nat) : Action Val :=
  .read fun s =>
    if let some p := barrier s.heap i k then .send (.intercept p (.has k))
    else if (Module.callableIn m s.heap i).isSome && Act.hiddenFunctionKey s.heap i k then
      match Act.extraProperty m s.heap i k with
      | some d => Act.pure (flag d.isSome)
      | none => .blocked "function property"
    else match Objects.search s.heap i k s.heap.nodes.length with
    | none => .blocked "invalid prototype path"
    | some (some _) => Act.pure (flag true)
    | some none =>
      match Act.fromRoot m s.heap i k with
      | some inherited => Act.pure (flag inherited)
      | none => .blocked "invalid prototype path"

def has (m : Module) (i : Nat) (k : Key) : Action Val :=
  through m i (key "has") (hasDirect m k) fun f handler target =>
    Act.bind (trap f handler target [keyValue k]) fun v =>
      if truth v then Act.pure (flag true)
      else Act.bind (mayHide m target k) fun _ => Act.pure (flag false)

end JsProof.Flow.Proxy

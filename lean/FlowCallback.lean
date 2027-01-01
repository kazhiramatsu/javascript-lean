import FlowObject
import FlowProxyTrap
import FlowCallbackProgram

/-!
Array callback methods. The iteration window is fixed after LengthOfArrayLike.
Each fresh property observation and each user call uses the current state.
The caller's permission is checked at each invocation, including a callback
passed through another array method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Callback
open Objects.ArrayCallback (Method Progress Control)
open Objects.Assign (lengthKey indexKey)

def has (i : Nat) (key : Key) : Action Bool :=
  .read fun s =>
    if let some p := Proxy.barrier s.heap i key then
      Act.bind (.send (.intercept p (.has key))) fun v => Act.pure (truth v)
    else match Objects.search s.heap i key s.heap.nodes.length with
    | none => .blocked "invalid indexed prototype path"
    | some hit => Act.pure hit.isSome

/-- For arrays, read an explicit constructor before deciding how to
allocate. A custom species needs a constructible-function model. The
omitted default constructor on Array.prototype is known in a fresh realm. -/
def species (m : Module) (i : Nat) : Action Unit :=
  .read fun s =>
    if (Proxy.barrier s.heap i (key "constructor")).isSome then
      Act.bind (Proxy.array s.heap i) fun arr =>
        if !arr then Act.pure ()
        else Act.bind (Act.readAt m i (key "constructor")) fun
          | .primitive .undef => Act.pure ()
          | .object _ => .blocked "custom array species"
          | _ => Act.stop .typeError
    else if !isArray s.heap i then Act.pure ()
    else
      match Objects.search s.heap i (key "constructor") s.heap.nodes.length with
      | none => .blocked "invalid constructor lookup"
      | some (some hit) =>
        Act.bind (Act.readOwn i hit.descriptor) fun
          | .primitive .undef => Act.pure ()
          | .object _ => .blocked "custom array species"
          | _ => Act.stop .typeError
      | some none =>
        let reaches := fun j => Objects.Prototypes.walk s.heap j (some i) s.heap.nodes.length
        if reaches (Module.arrayProto m) = some true || reaches 0 = some false then Act.pure ()
        else .blocked "non-array legacy constructor"

def callable (m : Module) (h : Heap) : Val → Bool
  | .object i => (Module.callableIn m h i).isSome
  | _ => false

def allocate (m : Module) (i n : Nat) : Action Nat :=
  Act.bind (species m i) fun _ => ArrayStore.allocate m n

def box : Val → Action Nat
  | .object i => Act.pure i
  | .primitive .null | .primitive .undef => Act.stop .typeError
  | _ => .blocked "array callback receiver wrapper"

def convert (size : Val) : Action Objects.ArraySearch.Offset :=
  Act.bind (ArrayStore.asNumber size) fun x => Act.pure (Objects.ArraySearch.truncate x)

def active (m : Module) : Effects World Request where
  box := Callback.box
  get := Act.readAt m
  has := Callback.has
  convert := Callback.convert
  callable := fun v => .read fun s => .done (Callback.callable m s.heap v)
  invoke := fun f => Act.invoke f.callback f.thisArg f.args
  allocate := Callback.allocate m
  create := ArrayStore.create
  observe := fun _ _ _ _ => .done ()

def Loop.store (q : Loop) (k : Nat) (v : Val) (next : Progress) : Action Control :=
  Algorithm.store ArrayStore.create q k v next

def Loop.result (q : Loop) (p : Progress) (k : Nat) (x answer : Val) : Action Control :=
  Algorithm.result ArrayStore.create q p k x answer

def Loop.present (q : Loop) (p : Progress) (k : Nat) (x : Val) : Action Control :=
  Algorithm.present ArrayStore.create (fun f => Act.invoke f.callback f.thisArg f.args) q p k x

def read (m : Module) (i : Nat) (k : Key) : Action (Option Val) := Algorithm.read (active m) i k

def Loop.probe (q : Loop) (m : Module) (k : Nat) : Action (Option Val) := Algorithm.probe (active m) q k

def Loop.tick (q : Loop) (m : Module) (p : Progress) (k : Nat) : Action Control :=
  Algorithm.tick (active m) q p k

theorem Loop.tick_eq (q : Loop) (m : Module) (p : Progress) (k : Nat) :
    q.tick m p k = Act.bind (q.probe m k) fun
      | none => Act.pure (.more p)
      | some x => q.present p k x := rfl

def complete (c : Objects.Completion Val) : Action Val := Algorithm.complete c

def Loop.scan (q : Loop) (m : Module) (p : Progress) (pos n : Nat) : Action Val :=
  Algorithm.scan (active m) q p pos n

theorem Loop.scan_zero (q : Loop) (m : Module) (p : Progress) (pos : Nat) :
    q.scan m p pos 0 = complete (q.finish p) := rfl

theorem Loop.scan_succ (q : Loop) (m : Module) (p : Progress) (pos n : Nat) :
    q.scan m p pos (n+1) = Act.bind (q.tick m p (q.index pos)) fun
      | .stop v => Act.pure v
      | .more next => q.scan m next (pos+1) n := rfl

def Loop.run (q : Loop) (m : Module) := q.scan m q.start 0 q.length

def ready (m : Module) (r : Objects.ArrayCallback.Request) (i n : Nat) : Action Loop :=
  .read fun s => Algorithm.select (allocate m) (callable m s.heap r.callback) r i n

def prepare (m : Module) (r : Objects.ArrayCallback.Request) : Action Loop :=
  Algorithm.prepare (active m) r

theorem prepare_eq (m : Module) (r : Objects.ArrayCallback.Request) :
    prepare m r = Act.bind (box r.receiver) fun i =>
      Act.bind (Act.readAt m i lengthKey) fun size =>
        Act.bind (convert size) fun n => ready m r i (Objects.ArraySearch.toLength n) := rfl

def request (method : Method) (receiver : Val) (args : List Val) : Objects.ArrayCallback.Request :=
  ⟨method,receiver,args.headD .undef,args.tail.head?⟩

def execute (m : Module) (method : Method) (receiver : Val) (args : List Val) : Action Val :=
  Act.bind (prepare m (request method receiver args)) fun q => q.run m

theorem specialization (m : Module) (method : Objects.ArrayCallback.Method) (v : Val) (args : List Val) :
    Callback.execute m method v args = Algorithm.execute (active m) (request method v args) := by
  rfl

end JsProof.Flow.Callback

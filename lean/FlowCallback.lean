import FlowObject
import ObjectArrayCallbackStep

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

structure Loop where
  request : Objects.ArrayCallback.Request
  receiver : Nat
  length : Nat
  target : Option Nat

def Loop.method (q : Loop) := q.request.method
def Loop.index (q : Loop) (pos : Nat) := (q.method.window q.length).index pos

def Loop.start (q : Loop) : Progress :=
  {accumulator := if q.method.folds then q.request.extra else none}

def Loop.finish (q : Loop) (p : Progress) : Objects.Completion Val :=
  match q.method with
  | .reduce | .reduceRight =>
    match p.accumulator with
    | none => .typeError
    | some v => .normal v
  | .map | .filter =>
    match q.target with
    | none => .typeError
    | some i => .normal (.object i)
  | .every => .normal (flag true)
  | .someOf => .normal (flag false)
  | .findIndex | .findLastIndex => .normal (.primitive (.number (.ofInt (-1))))
  | _ => .normal .undef

def Loop.callFor (q : Loop) (p : Progress) (k : Nat) (x : Val) : Option Objects.ArrayCallback.Invocation :=
  let args := [x,num k,.object q.receiver]
  if q.method.folds then p.accumulator.map fun acc => ⟨q.request.callback,.undef,acc::args⟩
  else some ⟨q.request.callback,q.request.extra.getD .undef,args⟩

def Loop.store (q : Loop) (k : Nat) (v : Val) (next : Progress) : Action Control :=
  match q.target with
  | none => .blocked "missing callback result array"
  | some id => Act.bind (ArrayStore.create id k v) fun _ => Act.pure (.more next)

def Loop.result (q : Loop) (p : Progress) (k : Nat) (x answer : Val) : Action Control :=
  match q.method with
  | .every => Act.pure (if truth answer then .more p else .stop (flag false))
  | .someOf => Act.pure (if truth answer then .stop (flag true) else .more p)
  | .find | .findLast => Act.pure (if truth answer then .stop x else .more p)
  | .findIndex | .findLastIndex => Act.pure (if truth answer then .stop (num k) else .more p)
  | .forEach => Act.pure (.more p)
  | .filter =>
    if truth answer then q.store p.outputIndex x {p with outputIndex := p.outputIndex+1}
    else Act.pure (.more p)
  | .map => q.store k answer p
  | .reduce | .reduceRight => Act.pure (.more {p with accumulator := some answer})

def Loop.present (q : Loop) (p : Progress) (k : Nat) (x : Val) : Action Control :=
  match q.callFor p k x with
  | none => Act.pure (.more {p with accumulator := some x})
  | some call =>
    Act.bind (Act.invoke call.callback call.thisArg call.args) (q.result p k x)

def has (i : Nat) (key : Key) : Action Bool :=
  .read fun s =>
    match Objects.search s.heap i key s.heap.nodes.length with
    | none => .blocked "invalid indexed prototype path"
    | some hit => Act.pure hit.isSome

def read (m : Module) (i : Nat) (k : Key) : Action (Option Val) :=
  Act.bind (Act.readAt m i k) fun x => Act.pure (some x)

def Loop.probe (q : Loop) (m : Module) (k : Nat) : Action (Option Val) :=
  let key := indexKey k
  match q.method.probe with
  | .includes => read m q.receiver key
  | _ => Act.bind (has q.receiver key) fun hit =>
    if hit then read m q.receiver key else Act.pure none

def Loop.tick (q : Loop) (m : Module) (p : Progress) (k : Nat) : Action Control :=
  Act.bind (q.probe m k) fun
    | none => Act.pure (.more p)
    | some x => q.present p k x

def complete : Objects.Completion Val → Action Val
  | .normal v => Act.pure v
  | .typeError => Act.stop .typeError
  | .throwValue v => Act.stop (.throwValue v)

def Loop.scan (q : Loop) (m : Module) (p : Progress) (pos : Nat) : Nat → Action Val
  | 0 => complete (q.finish p)
  | n+1 =>
    Act.bind (q.tick m p (q.index pos)) fun
      | .stop v => Act.pure v
      | .more next => q.scan m next (pos+1) n

def Loop.run (q : Loop) (m : Module) := q.scan m q.start 0 q.length

/-- For arrays, read an explicit constructor before deciding how to
allocate. A custom species needs a constructible-function model. The
omitted default constructor on Array.prototype is known in a fresh realm. -/
def species (m : Module) (i : Nat) : Action Unit :=
  .read fun s =>
    if !isArray s.heap i then Act.pure ()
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

def callable (m : Module) : Val → Bool
  | .object i => (Module.callableAt m i).isSome
  | _ => false

def allocate (m : Module) (i n : Nat) : Action Nat :=
  Act.bind (species m i) fun _ => ArrayStore.allocate m n

def box : Val → Action Nat
  | .object i => Act.pure i
  | .primitive .null | .primitive .undef => Act.stop .typeError
  | _ => .blocked "array callback receiver wrapper"

def convert (size : Val) : Action Objects.ArraySearch.Offset :=
  Act.bind (ArrayStore.asNumber size) fun x => Act.pure (Objects.ArraySearch.truncate x)

def ready (m : Module) (r : Objects.ArrayCallback.Request) (i n : Nat) : Action Loop :=
  if callable m r.callback then
    match r.method.allocation n with
    | none => Act.pure ⟨r,i,n,none⟩
    | some len => Act.bind (allocate m i len) fun a => Act.pure ⟨r,i,n,some a⟩
  else Act.stop .typeError

def prepare (m : Module) (r : Objects.ArrayCallback.Request) : Action Loop :=
  Act.bind (box r.receiver) fun i =>
    Act.bind (Act.readAt m i lengthKey) fun size =>
      Act.bind (convert size) fun n => ready m r i (Objects.ArraySearch.toLength n)

def request (method : Method) (receiver : Val) (args : List Val) : Objects.ArrayCallback.Request :=
  ⟨method,receiver,args.headD .undef,args.tail.head?⟩

def execute (m : Module) (method : Method) (receiver : Val) (args : List Val) : Action Val :=
  Act.bind (prepare m (request method receiver args)) fun q => q.run m

end JsProof.Flow.Callback

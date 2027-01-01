import FlowCompletion
import ObjectArrayCallbackStep

/-!
An array method can run against the program's own object semantics, or
against the primitive hooks of a Test262 profile. The control structure is
identical. Both interpretations use Flow requests for function calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Callback
open Objects.ArrayCallback (Control Progress)
open Objects.Assign (indexKey lengthKey)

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

def view {S : Type} (q : Objects.ArrayCallback.Loop S) : Loop := ⟨q.request,q.receiver,q.length,q.target⟩

theorem truth_same (x : Val) : Objects.ArrayCallback.truth x = truth x := by cases x <;> rfl

def Loop.plan (l : Loop) (p : Progress) (k : Nat) :
    Objects.Completion (Option Val) → Option Objects.ArrayCallback.Invocation
  | .normal (some x) => l.callFor p k x
  | _ => none

abbrev Job (W Q A : Type) := Plan W Q Reply (Exit A)

structure Effects (W Q : Type) where
  box : Val → Job W Q Nat
  get : Nat → Key → Job W Q Val
  has : Nat → Key → Job W Q Bool
  convert : Val → Job W Q Objects.ArraySearch.Offset
  callable : Val → Plan W Q Reply Bool
  invoke : Objects.ArrayCallback.Invocation → Job W Q Val
  allocate : Nat → Nat → Job W Q Nat
  create : Nat → Nat → Val → Job W Q Unit
  observe : Loop → Progress → Nat → Exit (Option Val) → Plan W Q Reply Unit

namespace Algorithm
variable {W Q A B : Type}

def pure (x : A) : Job W Q A := .done (.ok x)
def stop (e : Abrupt) : Job W Q A := .done (.error e)
def bind (p : Job W Q A) (k : A → Job W Q B) : Job W Q B :=
  p.bind fun
  | .ok x => k x
  | .error e => stop e

def select (allocate : Nat → Nat → Job W Q Nat) (ok : Bool) (r : Objects.ArrayCallback.Request) (i n : Nat) :
    Job W Q Loop :=
  if ok then
    match r.method.allocation n with
    | none => pure ⟨r,i,n,none⟩
    | some len => bind (allocate i len) fun a => pure ⟨r,i,n,some a⟩
  else stop .typeError

def ready (ops : Effects W Q) (r : Objects.ArrayCallback.Request) (i n : Nat) : Job W Q Loop :=
  (ops.callable r.callback).bind fun b => select ops.allocate b r i n

def prepare (ops : Effects W Q) (r : Objects.ArrayCallback.Request) : Job W Q Loop :=
  bind (ops.box r.receiver) fun i =>
    bind (ops.get i lengthKey) fun size =>
      bind (ops.convert size) fun n => ready ops r i (Objects.ArraySearch.toLength n)

def read (ops : Effects W Q) (i : Nat) (k : Key) : Job W Q (Option Val) :=
  bind (ops.get i k) fun x => pure (some x)

def probe (ops : Effects W Q) (q : Loop) (k : Nat) : Job W Q (Option Val) :=
  let key := indexKey k
  match q.method.probe with
  | .includes => read ops q.receiver key
  | _ => bind (ops.has q.receiver key) fun hit =>
    if hit then read ops q.receiver key else pure none

abbrev Create (W Q : Type) := Nat → Nat → Val → Job W Q Unit
abbrev Invoke (W Q : Type) := Objects.ArrayCallback.Invocation → Job W Q Val

def store (create : Create W Q) (q : Loop) (k : Nat) (v : Val) (next : Progress) : Job W Q Control :=
  match q.target with
  | none => .blocked "missing callback result array"
  | some id => bind (create id k v) fun _ => pure (.more next)

def result (create : Create W Q) (q : Loop) (p : Progress) (k : Nat) (x answer : Val) :
    Job W Q Control :=
  match q.method with
  | .every => pure (if truth answer then .more p else .stop (flag false))
  | .someOf => pure (if truth answer then .stop (flag true) else .more p)
  | .find | .findLast => pure (if truth answer then .stop x else .more p)
  | .findIndex | .findLastIndex => pure (if truth answer then .stop (num k) else .more p)
  | .forEach => pure (.more p)
  | .filter =>
    if truth answer then store create q p.outputIndex x {p with outputIndex := p.outputIndex+1}
    else pure (.more p)
  | .map => store create q k answer p
  | .reduce | .reduceRight => pure (.more {p with accumulator := some answer})

def present (create : Create W Q) (invoke : Invoke W Q) (q : Loop) (p : Progress) (k : Nat) (x : Val) : Job W Q Control :=
  match q.callFor p k x with
  | none => pure (.more {p with accumulator := some x})
  | some call => bind (invoke call) (result create q p k x)

def next (k : A → Job W Q B) : Exit A → Job W Q B := fun
  | .ok x => k x
  | .error e => stop e

def consume (ops : Effects W Q) (q : Loop) (p : Progress) (k : Nat)
    (slot : Exit (Option Val)) : Job W Q Control :=
  next (fun
    | none => pure (.more p)
    | some x => present ops.create ops.invoke q p k x) slot

def tick (ops : Effects W Q) (q : Loop) (p : Progress) (k : Nat) : Job W Q Control :=
  (probe ops q k).bind fun slot =>
    (ops.observe q p k slot).bind fun _ => consume ops q p k slot

def complete : Objects.Completion Val → Job W Q Val
  | .normal v => pure v
  | .typeError => stop .typeError
  | .throwValue v => stop (.throwValue v)

def scan (ops : Effects W Q) (q : Loop) (p : Progress) (pos : Nat) : Nat → Job W Q Val
  | 0 => complete (q.finish p)
  | n+1 =>
    bind (tick ops q p (q.index pos)) fun
      | .stop v => pure v
      | .more next => scan ops q next (pos+1) n

def execute (ops : Effects W Q) (r : Objects.ArrayCallback.Request) : Job W Q Val :=
  bind (prepare ops r) fun q => scan ops q q.start 0 q.length

end Algorithm

theorem prepared_ops {S : Type} {ops : Objects.ArrayCallback.Ops S}
    {q : Objects.ArrayCallback.Loop S} {h t : Objects.Heap S} {r : Objects.ArrayCallback.Request}
    (seen : Objects.ArrayCallback.prepare ops h r = some (.normal q,t)) : q.ops = ops := by
  obtain ⟨⟨boxed,_⟩,_,length⟩ := Objects.Assign.bind_some_iff.mp seen
  cases boxed with
  | normal i =>
    obtain ⟨⟨size,_⟩,_,measure⟩ := Objects.Assign.bind_some_iff.mp length
    cases size with
    | normal v =>
      obtain ⟨⟨measured,_⟩,_,ready⟩ := Objects.Assign.bind_some_iff.mp measure
      cases measured with
      | normal n =>
        unfold Objects.Outcome.bind at ready
        dsimp only at ready
        rw [Objects.ArrayCallback.ready] at ready
        split at ready
        · split at ready
          · cases ready; rfl
          · obtain ⟨⟨target,_⟩,_,eq⟩ := Objects.Assign.map_some ready
            cases target <;> cases eq
            rfl
        · cases ready
      | _ => cases ready
    | _ => cases measure
  | _ => cases length

end JsProof.Flow.Callback

import Test262PromiseFollowProvide

/-!
Call passes exactly one argument. The projected arguments object retains its numeric zero property, length and receiver. A thrown Test262Error propagates out of the static method. Successful completion returns the constructor's object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFollow
open Objects (Object ObjectId)
open GeneratorMeta (key objectProto num)
open PromiseBirth (thisBinding)

def Body.binding (strict : Bool) : Body → V
  | .record _ directive => thisBinding (strict || directive)
  | _ => thisBinding strict

def Body.ticks : Body → Bool
  | .increment => true
  | .record tick _ => tick
  | _ => false

structure Call where
  site : Method
  body : Body
  receiver : V
  arguments : List V
  deriving Repr

def select (strict : Bool) (r : Ready) (op : Method) (x : V) : Call :=
  let body := r.callbacks.select op
  ⟨op,body,body.binding strict,[x]⟩

def argsObject (x : V) : Object :=
  {prototype := some objectProto,properties := [
    (key "0",.fresh x),(key "length",.data (num 1) true false true)]}

structure Result where
  world : World
  memory : Memory
  count : Nat
  receiver : Option V := none
  args : Option ObjectId := none
  answer : Objects.Completion V
  deriving Repr

def success (r : Ready) (c : Nat) : Result :=
  {world := r.world,memory := r.memory,count := c,answer := .normal (.object r.object)}

def throwing (r : Ready) (c : Nat) : Result :=
  let (err,h) := PromiseBirth.throwTestError r.world.heap
  {world := {r.world with heap := h},memory := r.memory,count := c,answer := err}

def saved (r : Ready) (c : Nat) (receiver argument : V) (tick : Bool) : Result :=
  let (id,t) := r.world.fresh .plain (argsObject argument)
  {success r (if tick then c+1 else c) with world := t,receiver := some receiver,args := some id}

def invoke (r : Ready) (count : Nat) (call : Call) : Option Result := do
  let [x] := call.arguments | none
  match call.body with
  | .skip => return success r count
  | .fail => return throwing r count
  | .increment => return success r (count+1)
  | .record tick _ => return saved r count call.receiver x tick

inductive Apply (r : Ready) (count : Nat) (call : Call) : Result → Prop where
  | skip {x} : call.arguments = [x] → call.body = .skip → Apply r count call (success r count)
  | fail {x} : call.arguments = [x] → call.body = .fail → Apply r count call (throwing r count)
  | increment {x} : call.arguments = [x] → call.body = .increment → Apply r count call (success r (count+1))
  | record {x tick directive} : call.arguments = [x] → call.body = .record tick directive →
    Apply r count call (saved r count call.receiver x tick)

theorem apply_iff {r c call t} : invoke r c call = some t ↔ Apply r c call t := by
  constructor
  · intro ok
    obtain ⟨op,body,receiver,args⟩ := call
    cases args with
    | nil => cases ok
    | cons x rest =>
      cases rest with
      | cons => cases ok
      | nil =>
        cases body with
        | skip => cases ok; exact .skip rfl rfl
        | fail => cases ok; exact .fail rfl rfl
        | increment => cases ok; exact .increment rfl rfl
        | record => cases ok; exact .record rfl rfl
  · intro h
    cases h with
    | skip args body | fail args body | increment args body | record args body =>
      rw [invoke,args,body]
      rfl

structure Outcome where
  constructor : Ready
  call : Call
  result : Result
  deriving Repr

def run (strict : Bool) (s : Setup) (m : Memory) (c : Nat) (f : Factory) (op : Method) :
    Option Outcome := do
  let r ← finish s m c f
  let call := select strict r op s.argument
  let t ← invoke r c call
  return ⟨r,call,t⟩

structure Runs (strict : Bool) (s : Setup) (m : Memory) (c : Nat)
    (f : Factory) (op : Method) (o : Outcome) : Prop where
  provided : Provided s m c f o.constructor
  dispatched : select strict o.constructor op s.argument = o.call
  called : Apply o.constructor c o.call o.result

theorem thenSome {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : β}
    (eq : x = some a) (ok : f a = some b) : x.bind f = some b := by
  rw [eq]
  exact ok

theorem run_iff {strict s m c f op t} : run strict s m c f op = some t ↔ Runs strict s m c f op t := by
  constructor
  · intro h
    obtain ⟨r,made,h⟩ := Async.bind_some h
    obtain ⟨u,called,h⟩ := Async.bind_some h
    cases h
    exact ⟨finish_iff.mp made,rfl,apply_iff.mp called⟩
  · intro h
    unfold run
    apply thenSome (finish_iff.mpr h.provided)
    have eq := h.dispatched
    change Option.bind (invoke t.constructor c (select strict t.constructor op s.argument)) _ = _
    rw [eq]
    exact thenSome (apply_iff.mpr h.called) rfl

end JsProof.Test262.PromiseFollow

import Test262IteratorGuardCalls

/-!
Method resolution, explicit or inherited receiver selection, and
argument creation precede all built-in checks. Object-valued limits
outside the supported ToPrimitive fragment are rejected before use.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorGuard
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Callback)
open Iteration.Guard (Edition Need)
open IteratorPlan (staticRead iterProto hidden)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)

def object (h : Memory) (o : Object) : V × Memory :=
  let (id,t) := h.allocate o
  (.object id,t)

def pack (p : ObjectId × Memory) : V × Memory := (.object p.1,p.2)

def receiver (s : State) : Receiver → Option (V × Memory)
  | .primitive d => some (.primitive d,s.heap)
  | .localVar x => do return (.object (← s.objects.lookup x),s.heap)
  | .call name => do return pack (generator s.heap (← s.generators.lookup name))
  | .logged label => some (pack (logged s.heap label))

def argument (s : State) (h : Memory) : Option Argument → Option (V × Memory)
  | none => some (.undef,h)
  | some (.term x) => do return (← termValue x,h)
  | some (.arrow fn) => some (pack (install h (.callback fn)))
  | some .plain => some (object h {prototype := some rootProto})
  | some .localObject => do return (.object (← s.objects.lookup "nonCallable"),h)
  | some (.coercible b) => some (pack (coercible h b))

def numeric : Option Argument → Bool
  | none | some (.term _) | some (.coercible (.throwError _)) |
    some (.coercible (.getError _)) | some (.coercible (.log ..)) => true
  | _ => false

structure Frame where
  self : V
  value : V
  heap : Memory

def lookupMethod (h : Memory) (i : ObjectId) (m : Method) : Bool :=
  decide (staticRead h i (key m.label) = some (.object m.id))

theorem method_get {h i m} (ok : lookupMethod h i m = true) :
    Get call h i (key m.label) (.object i) h.nodes.length (.normal (.object m.id),h) :=
  IteratorPlan.static_get (of_decide_eq_true ok) call

def prepare (s : State) (r : Request) : Option Frame := do
  guard (need r.method != .limit || numeric r.arg)
  if r.explicit then guard (lookupMethod s.heap iterProto r.method)
  let (self,t) ← receiver s r.base
  if !r.explicit then
    let .object i := self | none
    guard (lookupMethod t i r.method)
  let (v,t) ← argument s t r.arg
  let (_,t) ← argument s t r.seed
  return ⟨self,v,t⟩

def emptyGenerator (s : State) (f : String) (v : Option Datum) : Option State := do
  guard ((s.generators.lookup f).isNone)
  return {s with generators := (f,v)::s.generators}

def introduce (s : State) (x : String) (newObj : ObjectId × Memory) : Option State := do
  guard ((s.objects.lookup x).isNone)
  return {s with heap := newObj.2,objects := (x,newObj.1)::s.objects}

def simple (s : State) : Cmd → Option State
  | .generator f v => emptyGenerator s f v
  | .instance x v => introduce s x (generator s.heap v)
  | .create x f => do introduce s x (generator s.heap (← s.generators.lookup f))
  | .object => introduce s "nonCallable" (s.heap.allocate {prototype := some rootProto})
  | .closable => introduce s "closable" (closable s.heap)
  | .customError => do
    guard ((s.heap.extra.errors.lookup "ShouldNotGetValueOf").isNone)
    return {s with heap := newClass s.heap "ShouldNotGetValueOf" rootProto}
  | .poison => do return {s with heap := ← poison s.heap}
  | .closed decl v => do
    guard (decide (decl = s.heap.extra.closed.isNone))
    return {s with heap := {s.heap with extra := {s.heap.extra with closed := some v}}}
  | .same v => do
    guard (decide (s.heap.extra.closed = some v))
    return s
  | .effects decl => do
    guard (decide (decl = s.heap.extra.effects.isNone))
    return {s with heap := {s.heap with extra := {s.heap.extra with effects := some []}}}
  | .compare expected => do
    let rev ← s.heap.extra.effects
    guard (decide (rev.reverse = expected))
    return s
  | .check .. => none
end JsProof.Test262.IteratorGuard

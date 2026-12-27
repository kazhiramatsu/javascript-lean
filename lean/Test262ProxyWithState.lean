import Test262ProxyWithSyntax

/-!
The ordinary graph is shared with proxy targets. Logs, lexical captures
and exceptions remain live even when a later lookup fails. The array
prototype projection exposes only length and the unscopables lookup
required for that name.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyWith
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ProxyCall (Env dataObject)

def objectCtor := 1
def assertionFn := 2
def typeCtor := 3
def refCtor := 4
def testCtor := 5
def objectToString := 6
def arrayProto := 7
def arrayMask := 8
def unscopables := Key.symbol 0

def root : Object := ({} : Object).put (key "toString") (.data (.object objectToString) true false true)

def primordials : Store :=
  let array := dataObject.put (key "length") (.data (num 0) true false false)
  let array := array.put unscopables (.data (.object arrayMask) false false true)
  ⟨[root,{},{},{},{},{},{},array,{}],()⟩

def Kind.name : Kind → String
  | .typeError => "TypeError"
  | .reference => "ReferenceError"
  | .testError => "Test262Error"

def Kind.ctor : Kind → ObjectId
  | .typeError => typeCtor
  | .reference => refCtor
  | .testError => testCtor

inductive Fault where
  | revoked | nonCallable | invariant | bindingGone
  | callback | getter | forbidden (m : Method)
  deriving Repr

def Fault.kind : Fault → Kind
  | .bindingGone => .reference
  | .callback | .getter | .forbidden _ => .testError
  | _ => .typeError

structure Wrapper where
  target : ObjectId
  handler : ObjectId
  off : Bool := false
  deriving Repr

abbrev Scope := List ObjectId
structure Closure where
  scope : Scope
  code : Getter
  deriving Repr

inductive Stage where
  | resolve | read | write
  deriving Repr

inductive Event where
  | lookup (stage : Stage) (obj : ObjectId) (x : String)
  | trap (m : Method) (proxy handler target : ObjectId) (k : Key)
  | getter (owner : ObjectId) (k : Key)
  | same (v : V)
  | caught (why : Fault)
  | compare (log : List Text)
  | descriptor (k : Key) (v : V)
  deriving Repr

def Event.observation : Event → Bool
  | .same .. | .caught .. | .compare .. | .descriptor .. => true
  | _ => false

def find {α} (i : ObjectId) : List (ObjectId × α) → Option α
  | [] => none
  | (x,a)::rest => if i == x then some a else find i rest

structure World where
  helper : Helpers
  heap : Store := primordials
  vars : Env := []
  wrappers : List (ObjectId × Wrapper) := []
  handlers : List (ObjectId × Handler) := []
  getters : List (ObjectId × Closure) := []
  records : List (ObjectId × ObjectId) := []
  logs : List (ObjectId × List Text) := []
  events : List Event := []
  deriving Repr

namespace World

def global (s : World) : String → Option V
  | "Object" => some (.object objectCtor)
  | "assert" => some (.object assertionFn)
  | "TypeError" => some (.object typeCtor)
  | "ReferenceError" => some (.object refCtor)
  | "Test262Error" => some (.object testCtor)
  | "toString" => some (.object objectToString)
  | x => ProxyCall.lookup s.vars x

def idOf (s : World) (x : String) : Option ObjectId := do
  let .object i ← s.global x | none
  return i

def ordinary (s : World) (i : ObjectId) : Option Object := do
  guard (i > arrayMask && (find i s.wrappers).isNone && (find i s.handlers).isNone &&
    (find i s.records).isNone && (find i s.getters).isNone && (find i s.logs).isNone)
  s.heap.node i

def replace (s : World) (i : ObjectId) (o : Object) : World :=
  {s with heap := s.heap.setNode i o}

def fresh (s : World) (o : Object) : ObjectId × World :=
  let (i,h) := s.heap.allocate o
  (i,{s with heap := h})

def assign (s : World) (x : String) (v : V) : Option World := do
  let vars ← ProxyCall.change s.vars x v
  return {s with vars}

def reserve : World → List String → Option World
  | s,[] => some s
  | s,x::xs => do
    let vars ← ProxyCall.bind s.vars x .undef
    reserve {s with vars} xs

def emit (s : World) (e : Event) : World := {s with events := s.events ++ [e]}

def lexicalClear (s : World) (scope : Scope) (x : String) : Bool :=
  scope.all fun i => (s.ordinary i).any fun obj =>
    obj.prototype == some 0 && (obj.own (key x)).isNone && (root.own (key x)).isNone

-- The shared literal reader includes undefined, NaN and signed
-- Infinity. They contain IdentifierReferences, even when used in a
-- comparison or as the right side of an assignment. Reject an
-- intercepting or otherwise unmodelled dynamic scope.
def constantClear (s : World) (scope : Scope) : V → Bool
  | .primitive .undef => s.lexicalClear scope "undefined"
  | .primitive (.number n) =>
    n.isFinite || s.lexicalClear scope (if n.isNaN then "NaN" else "Infinity")
  | _ => true

def raw (s : World) (scope : Scope) : Atom → Option (V × World)
  | .value v => do
    guard (s.constantClear scope v)
    return (v,s)
  | .name x => do
    guard (s.lexicalClear scope x)
    return (← s.global x,s)
  | .empty =>
    let (i,t) := s.fresh dataObject
    some (.object i,t)
  | .unscopables => do
    guard (s.lexicalClear scope "Symbol")
    return (.symbol 0,s)

def addGetter (s : World) (owner : ObjectId) (k : Key) (scope : Scope)
    (g : Getter) (literal : Bool) : Option World := do
  let o ← s.ordinary owner
  guard (o.extensible && (o.own k).isNone)
  let (id,t) := s.fresh {}
  let t := t.replace owner (o.put k (.accessor (some id) none literal literal))
  return {t with getters := (id,⟨scope,g⟩)::t.getters}

def literal (s : World) (scope : Scope) (obj : Literal) : Option (ObjectId × World) := do
  let (o,s) ← match obj.field with
    | none => some (dataObject,s)
    | some (x,v) => do
      let (r,t) ← s.raw scope v
      pure (dataObject.put (key x) (.fresh r),t)
  let (i,t) := s.fresh o
  match obj.getter with
  | none => return (i,t)
  | some g =>
    guard (t.lexicalClear scope "Symbol")
    return (i,← t.addGetter i unscopables scope g true)

def array (s : World) : ObjectId × World :=
  let (i,t) := s.fresh {}
  (i,{t with logs := (i,[])::s.logs})

def push (s : World) (x : String) (text : Text) : Option World := do
  let id ← s.idOf x
  let prev ← find id s.logs
  return {s with logs := (id,prev ++ [text])::s.logs}

end World
end JsProof.Test262.ProxyWith

import Test262GeneratorMetaEval

/-!
Exception checks select the actual callee and inspect capability or
internal-slot failures. The restricted accessor also executes OrdinaryGet
or OrdinarySet. An optional catch rethrows only a distinct error.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMeta
open Values Objects

inductive Reason where
  | nonConstructor (id : ObjectId)
  | nonCallable (id : ObjectId)
  | invalidReceiver (f : Method) (v : V) (arg : Option Datum)
  | inherited (f : ObjectId) (field : String) (write : Bool)
  deriving Repr

structure Raised where
  reason : Reason
  error : ObjectId
  final : World
  deriving Repr

-- The error payload can be checked for TypeError and for identity
-- against an earlier Test262Error. Its own properties never escape.
def failAt (h : World) (reason : Reason) : Raised :=
  let (i,t) := h.fresh .partialObject {}
  ⟨reason,i,t⟩

def World.constructError (h : World) (i : ObjectId) : Option Raised := do
  guard (!(h.role i).constructible)
  return failAt h (.nonConstructor i)

def World.receiverError (h : World) (method : Method) (v : V)
    (arg : Option Datum) : Option Raised := do
  guard (h.validator v).isNone
  return failAt h (.invalidReceiver method v arg)

def poisonCall : Calls Unit := fun f _ _ h =>
  if f = throwTypeError then (.typeError,h) else (.normal .undef,h)

def World.restricted (h : World) (i : ObjectId) (x : String) (write : Bool) :
    Option Raised := do
  let .generator _ := h.role i | none
  if write then
    let (v,t) ← h.literal none
    let (.typeError,u) ← Objects.set poisonCall t.heap i (key x) v (.object i) 12 | none
    return failAt {t with heap := u} (.inherited i x true)
  let (.typeError,u) ← Objects.get poisonCall h.heap i (key x) (.object i) 12 | none
  return failAt {h with heap := u} (.inherited i x false)

def World.select (h : World) (i : ObjectId) (m : Method) : Option ObjectId := do
  let .object f ← h.data i (key m.name) | none
  guard (f == m.id)
  return f

def rethrow (expected : Option ObjectId) (r : Raised) : Option Raised := do
  guard (expected != some r.error)
  return r

def World.newMethod (h : World) (f : String) (m : Method) (catching : Bool) :
    Option Raised := do
  let (i,t) := h.generator f {}
  let (expected,u) := if catching then
      let (j,u) := t.fresh .partialObject {}
      (some j,u)
    else (none,t)
  let (.object it,s) ← u.apply i none [] | none
  let selected ← s.select it m
  let r ← s.constructError selected
  rethrow expected r

def Trial.run (h : World) : Trial → Option Raised
  | .construct x _ _ => do
    let .object i ← h.read x | none
    h.constructError i
  | .noncallable x => do
    let .object i ← h.read x | none
    guard (!(h.role i).callable)
    return failAt h (.nonCallable i)
  | .restricted x k write => do
    let .object i ← h.read x | none
    h.restricted i k write
  | .badReceiver x m receiver arg => do
    let .object i ← h.read x | none
    let _ ← h.select i m
    let (r,t) ← receiver.eval h ""
    t.receiverError m r.value arg
  | .method f _ m recover => h.newMethod f m recover.isSome
end JsProof.Test262.GeneratorMeta

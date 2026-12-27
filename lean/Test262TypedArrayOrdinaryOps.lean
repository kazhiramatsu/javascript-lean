import Test262TypedArrayOrdinaryFrame

/-! The evaluator uses ordinary internal methods after routing each
property key. It compares completion tags after the effects, preserving
the resulting heap. A bare assignment or delete requires success in
both modes. Reflect.set also observes a normal false result. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayOrdinary
open Objects TypedArrayIndex
open Values (Datum Text)

inductive Operation where
  | get
  | has
  | own (field : Access)
  | put (value : Datum)
  | define (d : Definition)
  | erase
  deriving Repr, Lean.ToExpr

def applyOp (h : Store) (id : ObjectId) (key : Key) : Operation → Option Result
  | .get => Objects.get call h id key (.object id) 4
  | .has => do
    let found ← search h id key 4
    return (.normal (flag found.isSome),h)
  | .own field => do
    let o ← h.node id
    let v ← observed field (o.own key)
    return (.normal v,h)
  | .put value => do
    let result ← Objects.set call h id key (.primitive value) (.object id) 4
    return Outcome.map flag result
  | .define d => do
    let o ← (prepare h d).2.node id
    let updated ← Objects.Properties.define o key (prepare h d).1
    return (.normal .undef,(prepare h d).2.setNode id updated)
  | .erase => do
    let o ← h.node id
    if (o.own key).all Descriptor.configurable then
      some (.normal (flag true),h.setNode id (o.erase key)) else none

inductive Action where
  | detach
  | property (parent : Bool) (ref : Reference) (op : Operation) (expected : Objects.Completion Objects.Value)
  deriving Repr, Lean.ToExpr

def base (parent : Bool) : ObjectId := if parent then 2 else 0

def detach (h : Store) := {h with extra := {h.extra with detached := true}}

def step (arg : Text) (h : Store) : Action → Option Store
  | .detach => if h.extra.detached then none else some (detach h)
  | .property parent ref op expected => do
    let (out,t) ← applyOp h (base parent) (ref.get arg) op
    if out = expected then some t else none

def run (arg : Text) (h : Store) : List Action → Option Store
  | [] => some h
  | a :: rest => do
    let t ← step arg h a
    run arg t rest

end JsProof.Test262.TypedArrayOrdinary

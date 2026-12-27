import Test262ObjectLiteralAccess
import Test262ObjectLiteralBuild

/-!
External values retained by identity (wrappers, arrays and the global)
cannot become property receivers. An anonymous function expression in
a prototype setter has no inferred key. Only that case exposes its name.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLiteral
open Values Objects

def Opaque.create (h : Store) : Opaque → V × Store
  | .global => (.object ObjectLiteral.global,h)
  | .boxed .. | .array .. =>
    let (i,t) := h.allocate {}
    (.object i,t)

def Initial.eval (h : Store) : Initial → Option (V × Store)
  | .source s => s.create h false
  | .opaque item => some (item.create h)
  | .literal es => build h es
  | .evalText code => evaluate h code
  | .snapshot x k => ObjectLiteral.snapshot h x k

def Initialized (h : Store) (v : V) (t : Store) : Initial → Prop
  | .source s => s.create h false = some (v,t)
  | .opaque item => item.create h = (v,t)
  | .literal es => Built h es v t
  | .evalText code => Evaluated h code v t
  | .snapshot x k => Snapshot h x k v t

theorem Initial.eval_sound {h e v t} (ok : Initial.eval h e = some (v,t)) : Initialized h v t e := by
  cases e with
  | source => exact ok
  | «opaque» => exact Option.some.inj ok
  | literal => exact build_sound ok
  | evalText => exact evaluate_sound ok
  | snapshot => exact snapshot_sound ok

def prototypeOf (h : Store) (x : String) : Option V := do
  let i ← receiver h x
  let o ← h.node i
  match o.prototype with
  | none => return .primitive .null
  | some p => return .object p

def callable (h : Store) (i : ObjectId) : Bool :=
  i == toStringId || i == ownId || (callback h i).isSome || h.extra.anonymous.contains i

def valueType (h : Store) : V → String
  | .primitive .undef => "undefined"
  | .primitive .null => "object"
  | .primitive (.flag _) => "boolean"
  | .primitive (.number _) => "number"
  | .primitive (.text _) => "string"
  | .primitive (.big _) => "bigint"
  | .symbol _ => "symbol"
  | .object i => if callable h i then "function" else "object"

def call (h : Store) (i : ObjectId) (v : V) (arg : Option Datum) : Option (V × Store) := do
  let .object f := v | none
  if f = toStringId then
    guard arg.isNone
    return (.primitive (.text (unitCodes "[object Object]")),h)
  let (.normal out,t) := invoke f (.object i) (arg.toList.map Objects.Value.primitive) h | none
  return (out,t)

def Expr.eval (h : Store) : Expr → Option (V × Store)
  | .ref r => do return (← r.eval h none .undef,h)
  | .field x k => do readAt h (← receiver h x) k
  | .call x k arg => do
    let i ← receiver h x
    let (v,t) ← readAt h i k
    ObjectLiteral.call t i v arg
  | .snapshot x k => ObjectLiteral.snapshot h x k
  | .prototype x => do return (← prototypeOf h x,h)
  | .prototypeName x => do
    let .object p ← prototypeOf h x | none
    guard (h.extra.nameless.contains p)
    return (.primitive (.text []),h)
  | .root => some (.object ObjectLiteral.root,h)
  | .toStringFunction => some (.object toStringId,h)
  | .instance x => do
    guard ((← prototypeOf h x) = .object ObjectLiteral.root)
    return (.primitive (.flag true),h)

def Term.eval (h : Store) (term : Term) : Option (V × Store) := do
  let (v,t) ← term.expr.eval h
  if term.typeOf then return (.primitive (.text (unitCodes (valueType t v))),t)
  return (v,t)

def PairEval (h : Store) (a b : Term) (x y : V) (t : Store) : Prop :=
  ∃ mid, a.eval h = some (x,mid) ∧ b.eval mid = some (y,t)

def owner (h : Store) (direct : Bool) (x : String) (k : Text) : Option Store := do
  let i ← receiver h x
  let o ← h.node i
  if direct then
    guard (o.own (key "hasOwnProperty") = none)
    guard (o.prototype = some root)
    guard ((readAt h i (unitCodes "hasOwnProperty")).any (fun a =>
      a.1 == .object ownId))
  guard ((o.own (.string k)).isSome)
  return h
end JsProof.Test262.ObjectLiteral

import Test262ProtoRealmSelection

/-!
Successful constructor forms. The projection records enough to check
all argument preconditions and the default prototype. Missing iterable
or callback protocols, invalid lengths and unrecognized calls fail.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProtoRealm
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
-- These exact signatures have no user-visible callback effects. Array
-- and AggregateError consume only intrinsic literal arrays. The Promise
-- executor and registry cleanup are both empty ordinary functions.
inductive Inputs where
  | empty
  | length (n : Nat)
  | strings (x y : Text)
  | yearMonth (y m : Nat)
  | emptyArray
  | emptyObject
  | executor
  | callback
  | view (shared : Bool)
  deriving Repr

inductive Callee where
  | builtin (f : Intrinsic)
  | generator (realm : Origin)
  | bound
  | proxy
  deriving Repr

inductive Plan where
  | simple (f : Intrinsic)
  | array (length : Nat) (items : List Text)
  | timestamp (n : Nat)
  | calendar (year month : Nat)
  | aggregate
  | view (shared : Bool)
  | promise
  | iterator (ignored : Nat)
  | cleanup
  | weakRef
  | generator (realm : Origin)
  | bound
  | proxy
  | fromEmpty
  | ofThree (x y z : Nat)
  deriving Repr

def Plan.fallback : Plan → Intrinsic
  | .simple f => f
  | .array .. => .array
  | .timestamp _ | .calendar .. => .date
  | .aggregate => .aggregateError
  | .view _ => .dataView
  | .promise => .promise
  | .iterator _ => .iterator
  | .cleanup => .finalizationRegistry
  | .weakRef => .weakRef
  | .generator _ => .generatorFunction
  | .proxy | .bound | .fromEmpty | .ofThree .. => .object

def Intrinsic.simple : Intrinsic → Bool
  | .object | .function | .number | .boolean | .string | .regExp
  | .arrayBuffer | .sharedArrayBuffer | .map | .setObject | .weakMap | .weakSet
  | .error | .evalError | .rangeError | .referenceError | .syntaxError
  | .typeError | .uriError => true
  | _ => false

def noArguments : Callee → Option Plan
  | .bound => some .bound
  | .proxy => some .proxy
  | .generator realm => some (.generator realm)
  | .builtin f =>
    if f = .array then some (.array 0 [])
    else if f.simple then some (.simple f)
    else none

def prepare (target : Callee) : Inputs → Option Plan
  | .empty => noArguments target
  | .length n => do
    let .builtin f := target | none
    match f with
    | .array =>
      if n < 4294967296 then some (.array n []) else none
    | .date => return .timestamp n
    | .iterator => return .iterator n
    | _ => none
  | .strings x y => do
    let .builtin .array := target | none
    return .array 2 [x,y]
  | .yearMonth y m => do
    let .builtin .date := target | none
    return .calendar y m
  | .emptyArray => do
    let .builtin .aggregateError := target | none
    return .aggregate
  | .emptyObject => do
    let .builtin .weakRef := target | none
    return .weakRef
  | .executor => do
    let .builtin .promise := target | none
    return .promise
  | .callback => do
    let .builtin .finalizationRegistry := target | none
    return .cleanup
  | .view shared => do
    let .builtin .dataView := target | none
    return .view shared

structure Product where
  identity : Nat
  plan : Plan
  parent : Link
  deriving Repr

def construct (a : Actor) (next : Nat) (p : Plan) : Product :=
  ⟨next,p,a.choose p.fallback⟩

inductive Constructed (a : Actor) (next : Nat) (p : Plan) : Product → Prop where
  | result : (∀ call, Select call a p.fallback link) → Constructed a next p ⟨next,p,link⟩

theorem constructed {a next p} : Constructed a next p (construct a next p) :=
  .result (fun call => (select_iff call).mp rfl)

theorem non_object {a next p product} (hit : Constructed a next p product)
    (fallback : NonObject a.current) (call : Calls Unit) :
    product.identity = next ∧ product.plan = p ∧
    product.parent = .intrinsic a.realm p.fallback := by
  cases hit with
  | result selected =>
    refine ⟨rfl,rfl,?_⟩
    exact selected_unique (selected call) (.fallback a.current (read_target a call) fallback)

theorem array_invalid {n : Nat} (big : 4294967296 ≤ n) :
    prepare (.builtin .array) (.length n) = none := by
  change (if n < 4294967296 then some (Plan.array n []) else none) = none
  exact ite_eq_right (Nat.not_lt.mpr big)

theorem array_ok {n : Nat} (small : n < 4294967296) :
    prepare (.builtin .array) (.length n) = some (.array n []) := by
  change (if n < 4294967296 then some (Plan.array n []) else none) = _
  exact ite_eq_left small

theorem helper_array (a : Actor) (n x y z : Nat) :
    (construct a n .fromEmpty).parent = a.choose .object ∧
    (construct a n (.ofThree x y z)).parent = a.choose .object := ⟨rfl,rfl⟩

theorem bound_forwards (a : Actor) (n : Nat) :
    (construct a n .bound).parent = a.choose .object := rfl

-- The target is an empty ordinary constructor. An empty handler has
-- no construct trap, so Construct forwards newTarget unchanged.
theorem proxy_forwards (a : Actor) (n : Nat) :
    construct a n .proxy = ⟨n,.proxy,a.choose .object⟩ := rfl

theorem dynamic_prototypes (a : Actor) (n : Nat) (r : Origin) :
    (construct a n (.generator r)).parent = a.choose .generatorFunction ∧
    (construct a n (.simple .function)).parent = a.choose .function := ⟨rfl,rfl⟩
end JsProof.Test262.ProtoRealm

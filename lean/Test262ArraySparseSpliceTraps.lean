import Test262ArraySparseSpliceRealm

/-!
The source has trap receives two arguments. Its third formal is
undefined and Reflect.get uses it as the explicit receiver. The result
is then converted to Boolean by the proxy. On the result side, writing
a key adjusts the backing Array length before the invariant check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparseSplice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArrayReserve (Size)
open ArraySparseExit (State Memory src handler proxy invoke plain trapStart enforce)
open ArraySparseProxy (Trap mark)
open ArraySparseExit (functionId functionProto callId arrayProto ctor stopProto throwAt sees Reads seen)
open ArraySpecies (ctorKey speciesKey)

open Proxies (Hooks)
open Properties (Fields)

def methodAt (h : Memory) (owner : Nat) (name : String) (expected : Nat) :
    Option (Outcome State (Option Nat)) := do
  let (.normal (.object f),t) ← Objects.get invoke h owner (key name) (.object owner)
    h.nodes.length | none
  guard (decide (f = expected))
  return (.normal (some f),t)

def hasCall (h : Memory) (f : Nat) (r : V) (args : List V) : Option (Outcome State V) := do
  guard (decide (f = hasId ∧ r = .object handler))
  let [.object i,.primitive (.text s)] := args | none
  guard (decide (i = src))
  let a := mark h "source.[[Has]]:" s
  Objects.get invoke a i (.string s) .undef a.nodes.length

def hasHooks : Proxies.Presence.Hooks State where
  link := link
  method := fun h owner => methodAt h owner "has" hasId
  call := hasCall

theorem missing_formal (h : Memory) (s : Text) :
    let a := mark h "source.[[Has]]:" s
    hasCall h hasId (.object handler) [.object src,.primitive (.text s)] =
      Objects.get invoke a src (.string s) .undef a.nodes.length := rfl

def getCall (n : Number) (h : Memory) (f owner target : Nat) (k : Key) (r : V) :
    Option (Outcome State V) := do
  guard (decide (f = getId ∧ owner = handler ∧ target = src ∧ r = .object proxy))
  let .string s := k | none
  let t := mark h "source.[[Get]]:" s
  if k = lengthKey then return (.normal (.primitive (.number n)),t)
  Objects.get invoke t target k r t.nodes.length

def hooks (n : Number) : Hooks State :=
  {Proxies.inert with
    link := link
    lookup := fun h owner method =>
      let response := match method with
        | .read => methodAt h owner "get" getId
        | .define => methodAt h owner "defineProperty" defineId
        | _ => none
      response.getD (.typeError,h)
    read := fun h f owner target k r => (getCall n h f owner target k r).getD (.typeError,h)}

def defineCall (h : Memory) (f owner target : Nat) (k : Key) (d : Fields) :
    Option (Outcome State Bool) := do
  guard (decide (f = defineId ∧ owner = resultHandler ∧ target = output))
  let .string s := k | none
  let t := mark h "target.[[DefineProperty]]:" s
  if k = key "0" ∨ k = key "1" then
    let o ← t.node target
    let u ← Arrays.Forward.apply o k d
    return (.normal true,t.setNode target u)
  return throwAt stopProto t

def definitions (n : Number) : Integrity.Proxy.Hooks State where
  base := hooks n
  define := fun h f owner i k d => (defineCall h f owner i k d).getD (.typeError,h)
  prevent := fun h _ _ _ => (.typeError,h)
  extensible := fun h _ _ _ => (.typeError,h)

def create (n : Number) (h : Memory) (i j : Nat) (v : V) : Option (Outcome State Unit) :=
  (Integrity.Proxy.define (definitions n) h i (indexKey j) (Arrays.Forward.fresh v)).map enforce

theorem stops (h : Memory) (v : V) :
    defineCall h defineId resultHandler output (indexKey 2) (Arrays.Forward.fresh v) =
      some (throwAt stopProto (mark h "target.[[DefineProperty]]:" (ascii "2"))) := rfl

def get (n : Number) (h : Memory) (i : Nat) (k : Key) :=
  Proxies.get (hooks n) invoke h i k (.object i)

def creation (n : Number) : ArraySpecies.Ops State where
  current := 0
  isArray := isArray
  get := get n
  kind := fun _ f => if f = custom then .constructor else if f = arrayCtor then .array 0 else .other
  fresh := fun _ _ => none
  construct := make

def edit (n : Number) : ArrayEdit.Ops State where
  base := {ArraySparseExit.direct.base with
    get := get n
    has := Proxies.Presence.run hasHooks}
  allocate := ArraySpecies.create (creation n)
  create := create n
  put := fun _ _ _ _ => none
  erase := fun _ _ _ => none

theorem raised (n : Number) (h : Memory) (v : V)
    (found : (hooks n).lookup h resultHandler .define = (.normal (some defineId),h)) :
    create n h resultProxy 2 v =
      some (throwAt stopProto (mark h "target.[[DefineProperty]]:" (ascii "2"))) := by
  rw [create,Integrity.Proxy.define,Proxies.trapped_after_lookup (hooks:=(definitions n).base)
    (i:=resultProxy) (t:=output) (by rfl) (by rfl) found]
  rfl

end JsProof.Test262.ArraySparseSplice

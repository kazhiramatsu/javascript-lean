import Test262AsyncIteratorProxyTarget
import ObjectIntegrityProxy
import ObjectProxySet
import ObjectDefineProperty
import Test262IntrinsicOwnMaterialize

/-!
ECMA-262 (2026) §§10.5.6 and 10.5.9. The call to Reflect.set has
no fourth argument, so its receiver is the raw target. Forwarding with
the outer proxy receiver would spuriously log a second definition.
The proxy descriptor object is fresh and Reflect.defineProperty reads
it back before applying the ordinary target update.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorProxy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open AsyncIteratorCopy (Item Cell Entries request asyncKey)
open AsyncIteratorObserve (checkArray ArrayContents confirmed orFail fieldLabel logId freshLog)
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (allocate waitOn unit)
open Assignments (ascii)


open Properties (Fields)
def conversions : Properties.Hooks State := ⟨IteratorCells.invoke,fun _ _ => false⟩

def writeTrap (h : Memory) (target : ObjectId) (k : Key) (value : V) :
    Option (Outcome State Bool) := do
  let t ← event h "set" label k
  Objects.set IteratorCells.invoke t target k value (.object target) t.nodes.length

def defineTrap (h : Memory) (target : ObjectId) (k : Key) (fields : Fields) :
    Option (Outcome State Bool) := do
  let (desc,t) := h.allocate (IntrinsicOwn.materialize root fields.complete)
  let u ← event t "defineProperty" label k
  let (.normal (.primitive (.flag ok)),z) ← Properties.defineProperty .reflect conversions u
    u.nodes.length (.object target) k (.object desc) | none
  return (.normal ok,z)

def base (c : Context) : Proxies.Hooks State :=
  {Proxies.inert with
    link := fun _ i => if i = c.proxy then .live c.target c.handler else .ordinary
    lookup := lookup c
    write := fun h f obj target k v receiver =>
      if f = c.setFn ∧ obj = c.handler ∧ target = c.target ∧ receiver = .object c.proxy then
        (writeTrap h target k v).getD (.typeError,h)
      else (.typeError,h)}

def hooks (c : Context) : Integrity.Proxy.Hooks State where
  base := base c
  prevent h _ _ _ := (.typeError,h)
  extensible h _ _ _ := (.typeError,h)
  define h f obj target k d :=
    if f = c.defineFn ∧ obj = c.handler ∧ target = c.target then
      (defineTrap h target k d).getD (.typeError,h)
    else (.typeError,h)

variable {h t z : Memory} {target : ObjectId} {k : Key} {v : V} {d : Fields}
  {c : Context} {o : Object}

theorem forwarded_set (ok : writeTrap h target k v = some (.normal true,z)) :
    ∃ u, event h "set" label k = some u ∧
      Set IteratorCells.invoke u target k v (.object target) u.nodes.length (.normal true,z) := by
  obtain ⟨u,logged,written⟩ := unpack ok
  exact ⟨u,logged,set_iff.mpr written⟩

theorem reflected {attrs : V}
    (ok : Properties.defineProperty .reflect conversions h h.nodes.length
      (.object target) k attrs = some (.normal (.primitive (.flag true)),z)) :
    ∃ d t before after, Properties.toDescriptor conversions h h.nodes.length attrs =
        some (.normal d,t) ∧ t.node target = some before ∧ Properties.Applied before k d after ∧
          z.node target = some after ∧ z = t.setNode target after := by
  unfold Properties.defineProperty at ok
  obtain ⟨⟨r,u⟩,read,done⟩ := unpack ok
  cases r with
  | normal fields =>
    have applied : Properties.Applies .reflect u target k fields
        (Properties.Method.reflect.result target true,z) := Properties.applyOne_iff.mp done
    obtain ⟨x,y,proof⟩ := applied.success
    exact ⟨fields,u,x,y,read,proof⟩
  | _ => cases done

theorem forwarded_define (ok : defineTrap h target k d = some (.normal true,z)) :
    ∃ desc t u, IntrinsicOwn.fromDescriptor h root (some d.complete) = (.normal (.object desc),t) ∧
      event t "defineProperty" label k = some u ∧
      Properties.defineProperty .reflect conversions u u.nodes.length (.object target) k
        (.object desc) = some (.normal (.primitive (.flag true)),z) := by
  obtain ⟨u,logged,ok⟩ := unpack ok
  obtain ⟨⟨r,w⟩,read,ok⟩ := unpack ok
  cases r with
  | normal value =>
    cases value with
    | primitive datum =>
      cases datum <;> cases ok
      exact ⟨_,_,_,rfl,logged,read⟩
    | _ => cases ok
  | _ => cases ok

theorem live (c : Context) (h : Memory) :
    (base c).link h c.proxy = .live c.target c.handler := ite_eq_left rfl

theorem ordinary (h : Memory) (apart : c.target ≠ c.proxy) :
    (base c).link h c.target = .ordinary := ite_eq_right apart

theorem define_invariant (apart : c.target ≠ c.proxy)
    (found : lookup c h c.handler .define = (.normal (some c.defineFn),t))
    (reported : defineTrap t c.target k d = some (.normal true,z))
    (hit : z.node c.target = some o) :
    Integrity.Proxy.define (hooks c) h c.proxy k d =
      Proxies.checked (Integrity.Proxy.honorsDefine o k d) z true := by
  apply Integrity.Proxy.define_claim (live c h) (ordinary h apart) found _ hit
  dsimp only [hooks]
  rw [ite_eq_left ⟨rfl,rfl,rfl⟩,reported]
  rfl

theorem set_invariant (apart : c.target ≠ c.proxy)
    (found : lookup c h c.handler .write = (.normal (some c.setFn),t))
    (reported : writeTrap t c.target k v = some (.normal true,z))
    (hit : z.node c.target = some o) :
    Proxies.set (base c) IteratorCells.invoke h c.proxy k v (.object c.proxy) =
      Proxies.checked (Proxies.honorsWrite v (o.own k)) z true := by
  apply Proxies.write_success (live c h) (ordinary h apart) found _ hit
  dsimp only [base]
  rw [ite_eq_left ⟨rfl,rfl,rfl,rfl⟩,reported]
  rfl
end JsProof.Test262.AsyncIteratorProxy

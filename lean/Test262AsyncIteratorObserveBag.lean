import Test262AsyncIteratorObserveAccessors

/-!
The bag observer wraps a primitive length only after Reflect.get.
The method accessors keep the original number and report calls to
the same fresh log. Native promise objects pass through unchanged.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorObserve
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
open AsyncIteratorCopy (Item Cell Entries request asyncKey World Ready Route)
open AsyncFromSync (Payload)
open AsyncIteratorMap (Loop Cursor)
open IteratorCells.Id (mapFn control next)
open Assignments (ascii)

def trap := mapFn
def primitiveGetter := IteratorCells.Id.throwFn
def otherGetter := IteratorCells.Id.species
def bagHandler := plain.put (key "get") (.fresh (.object trap))
def observer :=
  (plain.put Conversion.valueOfKey (.accessor (some primitiveGetter) none true true)).put
    Conversion.toStringKey (.accessor (some otherGetter) none true true)

def bag (n : Nat) (xs : Entries) : AsyncIteratorCopy.InputState :=
  let s := AsyncIteratorCopy.plainInput plain (some n) xs
  {s with heap:=(s.heap.setNode logId freshLog).setNode holder bagHandler}

def makeObserver (h : Memory) (k : Key) (v : V) : Option Response := do
  match v with
  | .primitive .undef | .object _ => return (.normal v,h)
  | .primitive (.number _) =>
    guard (decide (k = lengthKey))
    let (i,t) := h.allocate observer
    return (.normal (.object i),{t with extra:={t.extra with wrapped:=some (i,v)}})
  | _ => none

theorem newObserver {h k n i t}
    (ok : makeObserver h k (.primitive (.number n)) = some (.normal (.object i),t)) :
    k = lengthKey ∧ h.node i = none ∧ t.node i = some observer ∧
    t.extra.wrapped = some (i,.primitive (.number n)) := by
  obtain ⟨_,size,rest⟩ := unpack ok
  cases rest
  exact ⟨of_decide_eq_true (guarded size),h.allocate_fresh observer,h.node_allocate observer,rfl⟩

def reflect (label : Text) (h : Memory) (k : Key) (receiver : V) : Option Response := do
  let t ← event h "get" label k
  let (.normal v,u) ← ordinaryRead [] t k receiver | none
  makeObserver u k v

theorem reflected {label h k receiver x z}
    (ok : reflect label h k receiver = some (.normal x,z)) :
    ∃ t u v, event h "get" label k = some t ∧
      Get (accessors []) t source k receiver t.nodes.length (.normal v,u) ∧
      makeObserver u k v = some (.normal x,z) := by
  obtain ⟨t,emit,ok⟩ := unpack ok
  obtain ⟨⟨r,u⟩,read,ok⟩ := unpack ok
  cases r with
  | normal v => exact ⟨t,u,v,emit,get_iff.mpr read,ok⟩
  | _ => cases ok

def proxy (label : Text) : Proxies.Hooks State :=
  {Proxies.inert with
   link := fun _ id => if id = bagId then .live source holder else .ordinary
   lookup := fun h receiver method =>
     if receiver = holder ∧ method = .read ∧
          Indexed.read h receiver (key "get") = some (.object trap)
     then (.normal (some trap),h) else (.typeError,h)
   read := fun h fn receiver target k self =>
     if fn = trap ∧ receiver = holder ∧ target = source ∧ self = .object bagId then
       orFail h (reflect label h k self) else (.typeError,h)}

def trapRead (s : Text) (h : Memory) (k : Key) :=
  Proxies.get (proxy s) (accessors []) h bagId k (.object bagId)

theorem checkedAfterEffects {label h k v t o}
    (handler : Indexed.read h holder (key "get") = some (.object trap))
    (run : reflect label h k (.object bagId) = some (.normal v,t))
    (node : t.node source = some o) :
    trapRead label h k = Proxies.checked (Proxies.honorsRead v (o.own k)) t v := by
  apply Proxies.read_normal (handler:=holder) (f:=trap) (h':=h) (t:=source) (o:=o) _ _ _ _ node
  · rfl
  · rfl
  · exact ite_eq_left ⟨rfl,rfl,handler⟩
  · simp only [proxy,run,orFail,true_and,ite_true]
end JsProof.Test262.AsyncIteratorObserve

import Test262AsyncIteratorNamesRead
import Test262AsyncIteratorLog
import Test262NumberText
import Test262Reflexivity
import ObjectProxyDispatch
import ObjectIteratorAppend

/-!
A method and a fresh target, handler and proxy are allocated for
each invocation. The propertyBagObserver trap logs before forwarding
with the original receiver. Its function-valued property is unchanged.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorNames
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
open AsyncIteratorReject.Assertion (allocate waitOn attach unit)
open Assignments (ascii)

def trap := IteratorCells.Id.throwFn
def thenKey := key "then"

-- The parser admits at most nine entries. Prove the compact spelling
-- directly for every supported index, independent of TypedArray code.
def title (index : Nat) : Option Text := do
  guard (decide (index < 9))
  return ascii "thenable_" ++ NumberText.digits index

set_option maxHeartbeats 1200000 in
theorem index_digits :
    IteratorCells.everyIndex (fun k => decide (NumberText.render (.ofNat k) =
        some (NumberText.digits k))) 9 = true := by kernel_rfl

theorem rendered {k s} (ok : title k = some s) :
    s = ascii "thenable_" ++ NumberText.spelling (.ofNat k) ∧
      NumericText.toNumber (NumberText.spelling (.ofNat k)) =
        some (NumberText.canonical (.ofNat k)) := by
  obtain ⟨_,bound,ok⟩ := unpack ok
  cases ok
  have render := of_decide_eq_true
    (IteratorCells.everyIndex_ok index_digits k (of_decide_eq_true (guarded bound)))
  obtain ⟨spelled,parsed⟩ := NumberText.render_iff.mp render
  rw [spelled]
  exact ⟨rfl,parsed⟩

def log (h : Memory) (s : Text) :=
  Iteration.Append.push h logId [.primitive (.text s)]

structure Context where
  name : Text
  argument : Nat
  index : Nat
  method : Nat
  target : Nat
  handler : Nat
  proxy : Nat

def target (fn : Nat) := plain.put thenKey (.fresh (.object fn))
def handler := plain.put (key "get") (.fresh (.object trap))

def create (name : Text) (x k : Nat) (h : Memory) : Context × Memory :=
  let (fn,t) := h.allocate plain
  let (base,t) := t.allocate (target fn)
  let (owner,t) := t.allocate handler
  let (proxy,t) := t.allocate {}
  (⟨name,x,k,fn,base,owner,proxy⟩,t)

def mapping (h : Memory) (msg : Text) (x k : Nat) : Option (Context × Memory) := do
  let t ← log h msg
  let name ← title k
  return create name x k t

def Context.getName (c : Context) := ascii "get " ++ fieldLabel c.name (ascii "then")
def Context.callName (c : Context) := ascii "call " ++ c.name ++ ascii ".then"

theorem allocated (name : Text) (x k : Nat) (h : Memory) :
    let (c,t) := create name x k h
    h.node c.method = none ∧ c.proxy ≠ c.target ∧
      t.node c.handler = some handler ∧ t.node c.proxy = some {} := by
  dsimp only [create]
  let t := (h.allocate plain).2
  let u := (t.allocate (target h.nodes.length)).2
  let z := (u.allocate handler).2
  have dist : z.nodes.length ≠ t.nodes.length := by
    have len : z.nodes.length = t.nodes.length+2 := by
      have top : z.nodes.length = u.nodes.length+1 := List.length_append
      have base : u.nodes.length = t.nodes.length+1 := List.length_append
      rw [top,base]
    rw [len]
    exact Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide))
  refine ⟨h.allocate_fresh plain,dist,?_,z.node_allocate {}⟩
  exact Heap.allocate_preserves (u.node_allocate handler) {}

def reflect (c : Context) (h : Memory) (receiver : V) : Option (Outcome State V) := do
  let t ← log h c.getName
  let (.normal fn,u) ← Objects.get IteratorCells.invoke t c.target thenKey receiver t.nodes.length | none
  guard (decide (fn = .object c.method))
  return (.normal fn,u)

def hooks (c : Context) : Proxies.Hooks State :=
  {Proxies.inert with
   link := fun _ id => if id = c.proxy then .live c.target c.handler else .ordinary
   lookup := fun h receiver method =>
     if receiver = c.handler ∧ method = .read ∧
          Indexed.read h receiver (key "get") = some (.object trap)
     then (.normal (some trap),h) else (.typeError,h)
   read := fun h fn receiver base k self =>
     if fn = trap ∧ receiver = c.handler ∧ base = c.target ∧ self = .object c.proxy ∧ k = thenKey then
       orFail h (reflect c h self) else (.typeError,h)}

def getThen (c : Context) (h : Memory) :=
  Proxies.get (hooks c) IteratorCells.invoke h c.proxy thenKey (.object c.proxy)

theorem entry {h text x k c t} (ok : mapping h text x k = some (c,t)) :
    c.argument = x ∧ c.index = k ∧
      c.name = ascii "thenable_" ++ NumberText.spelling (.ofNat k) ∧
      ∃ u, log h text = some u ∧ u.node c.method = none ∧
        c.proxy ≠ c.target ∧ t.node c.handler = some handler ∧ t.node c.proxy = some {} := by
  obtain ⟨u,msg,ok⟩ := unpack ok
  obtain ⟨name,title,ok⟩ := unpack ok
  have got := allocated name x k u
  cases ok
  exact ⟨rfl,rfl,(rendered title).1,u,msg,got⟩

theorem reflected {c h self f t} (ok : reflect c h self = some (.normal f,t)) :
    f = .object c.method ∧ ∃ u, log h c.getName = some u ∧
      Get IteratorCells.invoke u c.target thenKey self u.nodes.length (.normal f,t) := by
  obtain ⟨u,msg,ok⟩ := unpack ok
  obtain ⟨⟨result,v⟩,read,ok⟩ := unpack ok
  cases result with
  | normal fn =>
    obtain ⟨_,method,ok⟩ := unpack ok
    cases ok
    exact ⟨of_decide_eq_true (guarded method),_,msg,get_iff.mpr read⟩
  | _ => cases ok

theorem inspected {c h f t o} (apart : c.target ≠ c.proxy)
    (got : Indexed.read h c.handler (key "get") = some (.object trap))
    (ran : reflect c h (.object c.proxy) = some (.normal f,t))
    (found : t.node c.target = some o) :
    getThen c h = Proxies.checked (Proxies.honorsRead f (o.own thenKey)) t f := by
  apply Proxies.read_normal (handler:=c.handler) (f:=trap) (h':=h) (t:=c.target) (o:=o)
    _ _ _ _ found
  · exact (ite_eq_left rfl : (if c.proxy = c.proxy then Proxies.Link.live c.target c.handler
        else .ordinary) = _)
  · exact (ite_eq_right apart : (if c.target = c.proxy then Proxies.Link.live c.target c.handler
        else .ordinary) = _)
  · exact ite_eq_left ⟨rfl,rfl,got⟩
  · simp only [hooks,ran,orFail,true_and,ite_true]

end JsProof.Test262.AsyncIteratorNames

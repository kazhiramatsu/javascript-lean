import Test262ArrayIncludesCall

/-!
A proxy with an ordinary empty target, a data handler and a get
trap. Logging is an actual push to the array currently bound to calls.
The post-trap descriptor invariant uses the updated heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayIncludes
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Read (binding value)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool eq3)
open ArrayPrepare.Read (small raises endRaises)
open ArraySearch (Method Request Query Trail Visits Searches)
open Proxies (Link)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)

abbrev target := source
abbrev proxyId := control
abbrev handler := expected
abbrev trapId := repeated

def handlerObject := plain.put (key "get") (.fresh (.object trapId))

def start :=
  let h := base (variableSlot plain (key "calls") .undef)
  (h.setNode handler handlerObject).setNode trapId fn

def reset (h : Memory) : Option (ObjectId × Memory) := do
  let (i,t) := h.allocate (literal [])
  return (i,← setValue t global (key "calls") (.object i))

def record (h : Memory) (s : Text) : Option Memory := do
  let .object i ← Indexed.read h global (key "calls") | none
  guard (checkedField h i (key "push") (.object pushId))
  let (.normal _,t) ← ArrayUpdate.invoke IteratorMutate.edit h (push i [.primitive (.text s)]) 2 | none
  return t

def Trap.answer (a : Trap) (s : Text) : Option V := do
  if s = Assignments.ascii "length" then return .primitive (.number a.length)
  let n ← NumericText.toNumber s
  return .primitive (.number (← Compound.ArithmeticNumber.product n a.multiplier))

def Trap.enter (a : Trap) (h : Memory) (k : Key) : Option (Outcome State V) := do
  let .string s := k | none
  let t ← record h s
  return (.normal (← a.answer s),t)

def Trap.proxy (a : Trap) : Proxies.Hooks State :=
  {Proxies.inert with
    link := fun _ i => if i = proxyId then .live target handler else .ordinary
    lookup := fun h j m =>
      if j = handler ∧ m = .read ∧ checkedField h j (key "get") (.object trapId) = true
        then (.normal (some trapId),h) else (.typeError,h)
    read := fun h f self base k r =>
      if f = trapId ∧ self = handler ∧ base = target ∧ r = .object proxyId
        then (a.enter h k).getD (.typeError,h) else (.typeError,h)}

def Trap.lookup (a : Trap) : Lookup :=
  fun h i k => Proxies.get a.proxy IteratorCells.invoke h i k (.object i)

variable {h t : Memory} {s : Text} {a : Trap} {k : Key} {v : V} {i : ObjectId}

theorem installed :
    start.node target = some plain ∧ start.node handler = some handlerObject ∧
    start.node trapId = some fn ∧ start.node proxyId = some plain := ⟨rfl,rfl,rfl,rfl⟩

theorem empty_log (ok : reset h = some (i,t)) :
    ∃ u, h.node i = none ∧ h.allocate (literal []) = (i,u) ∧
      Set IteratorCells.invoke u global (key "calls") (.object i) (.object global)
        u.nodes.length (.normal true,t) := by
  obtain ⟨_,w,rest⟩ := unpack ok
  cases rest
  exact ⟨_,h.allocate_fresh (literal []),rfl,assigned w⟩

theorem recorded (ok : record h s = some t) :
    ∃ i, Get IteratorCells.invoke h global (key "calls") (.object global)
          h.nodes.length (.normal (.object i),h) ∧
      Get IteratorCells.invoke h i (key "push") (.object i)
        h.nodes.length (.normal (.object pushId),h) ∧
      ∃ n v, ArrayUpdate.Executes IteratorMutate.edit h (push i [.primitive (.text s)]) (.normal v,t) n ∧ n ≤ 2 := by
  obtain ⟨x,get,rest⟩ := unpack ok
  cases x with
  | object =>
    obtain ⟨_,seen,rest⟩ := unpack rest
    obtain ⟨⟨status,_⟩,ran,done⟩ := unpack rest
    cases status with
    | normal =>
      cases done
      obtain ⟨_,steps,n⟩ := ArrayUpdate.invoke_iff.mp ran
      exact ⟨_,Indexed.get_data get _,checked_get (guarded seen),_,_,steps,n⟩
    | _ => cases done
  | _ => cases rest

theorem dispatched (a : Trap) (h : Memory) (k : Key) :
    a.lookup h proxyId k =
      if checkedField h handler (key "get") (.object trapId) = true then
        Proxies.validate target ((a.enter h k).getD (.typeError,h))
          (fun obj v => Proxies.honorsRead v (obj.own k))
      else some (.typeError,h) := by
  split
  next actual =>
    have yes : a.proxy.lookup h handler .read = (.normal (some trapId),h) :=
      ite_eq_left ⟨rfl,rfl,actual⟩
    rw [Trap.lookup,Proxies.get,Proxies.trapped_after_lookup
      (t:=target) (handler:=handler) rfl rfl yes]
    rfl
  next absent =>
    have no : a.proxy.lookup h handler .read = (.typeError,h) :=
      ite_eq_right (fun y => absent y.2.2)
    rw [Trap.lookup,Proxies.get,Proxies.dispatch]
    change (a.proxy.lookup h handler .read).bind _ = _
    rw [no];rfl

theorem read (ok : a.lookup h proxyId k = some (.normal v,t)) :
    Get IteratorCells.invoke h handler (key "get") (.object handler) h.nodes.length
      (.normal (.object trapId),h) ∧
    ∃ s o, k = .string s ∧ record h s = some t ∧ a.answer s = some v ∧
      t.node target = some o ∧ Proxies.honorsRead v (o.own k) = true := by
  rw [dispatched] at ok
  split at ok
  next actual =>
    refine ⟨checked_get actual,?_⟩
    cases invoke : a.enter h k with
    | none => rw [invoke] at ok;cases ok
    | some pair =>
      rw [invoke] at ok
      cases k with
      | symbol => cases invoke
      | string s =>
        obtain ⟨_,logged,last⟩ := unpack invoke
        obtain ⟨_,answer,done⟩ := unpack last
        cases done
        obtain ⟨_,node,checked⟩ := unpack ok
        unfold Proxies.checked at checked
        split at checked
        next yes => cases checked;exact ⟨_,_,rfl,logged,answer,node,yes⟩
        next => cases checked
  next => cases ok
end JsProof.Test262.ArrayIncludes

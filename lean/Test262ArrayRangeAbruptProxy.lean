import Test262ArrayRangeAbruptSetup

/-!
Traps receive their handler as this and exactly target and key. The
handler contains only the parsed method. A missing Get trap forwards
with the original Proxy receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayRangeAbrupt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open ArrayCopy (boolProto)
open ArrayAt.Read (series)
open IteratorCells.Id (numberProto stringProto)

open Properties (Fields)
open ArrayThis.Read (eq3)
open ArrayEdge.Read (throwing)
open Proxies

def link (_ : Memory) (i : ObjectId) : Link :=
  if i = proxyId then .live source handler else .ordinary

def lookup (k : Key) (h : Memory) (i : ObjectId) :
    Option (Outcome State (Option ObjectId)) := do
  guard (decide (i = handler))
  match ← Indexed.read h i k with
  | .primitive .undef => return (.normal none,h)
  | .object f => if f = trapId then return (.normal (some f),h) else none
  | _ => none

def Trap.result (k : V) : Trap → Bool
  | .has => true
  | .remove expected => decide (k = .primitive (.text expected))

def callTrap (x : Trap) (h : Memory) (f : ObjectId) (self : V) : List V → Option Reply
  | [target,k] => do
    guard (decide (f = trapId ∧ self = .object handler ∧ target = .object source))
    if x.result k then return ArrayCopy.raise ArrayCopy.testProto h
    return (.normal .undef,h)
  | _ => none

def hooks (trap : Trap) (k : Key) : Presence.Hooks State :=
  ⟨link,lookup k,callTrap trap⟩

def hasKey := key "has"
def deleteKey := key "deleteProperty"

def address (h : Memory) (i : ObjectId) (k : Key) : Option Reply := do
  guard (checkedField h handler (key "get") .undef)
  Proxies.get {Proxies.inert with link:=link} ArrayCopy.inactive h i k (.object i)

variable {h : Memory} {k : Key} {v : V} {target : ObjectId} {s : Text}

theorem forwarded (present : checkedField h handler (key "get") .undef = true) :
    Get IteratorCells.invoke h handler (key "get") (.object handler) h.nodes.length
      (.normal .undef,h) ∧
    address h proxyId k = Objects.get ArrayCopy.inactive h source k (.object proxyId)
      h.nodes.length := by
  refine ⟨checked_get present,?_⟩
  rw [address,present]
  rfl

theorem received {x : Trap} {f self xs e t}
    (ran : callTrap x h f self xs = some (.throwValue e,t)) :
    f = trapId ∧ self = .object handler ∧ ∃ k, xs = [.object source,k] ∧
      x.result k = true ∧ (Completion.throwValue e,t) = ArrayCopy.raise ArrayCopy.testProto h := by
  match xs with
  | [target,k] =>
    obtain ⟨_,valid,done⟩ := unpack ran
    obtain ⟨fn,obj,rfl⟩ := of_decide_eq_true (guarded valid)
    cases answer : x.result k with
    | true =>
      rw [answer] at done
      exact ⟨fn,obj,k,rfl,answer,(Option.some.inj done).symm⟩
    | false => rw [answer] at done;cases done
  | [] | [_] | _::_::_::_ => cases ran

theorem throw_has (installed : checkedField h handler hasKey (.object trapId) = true) :
    Presence.run (hooks .has hasKey) h proxyId k =
      some (.throwValue (exception ArrayCopy.testProto h).1,(exception ArrayCopy.testProto h).2) := by
  have chosen : lookup hasKey h handler = some (.normal (some trapId),h) := by
    rw [lookup,of_decide_eq_true installed]
    rfl
  rw [Presence.run,show (hooks .has hasKey).link h proxyId = .live source handler from rfl]
  dsimp only
  rw [ite_eq_left (show (hooks .has hasKey).link h source = .ordinary from rfl),
    Outcome.after,show (hooks .has hasKey).method h handler = _ from chosen]
  rfl

theorem throw_delete
    (installed : checkedField h handler deleteKey (.object trapId) = true) :
    Removal.run (hooks (.remove s) deleteKey) h proxyId (.string s) =
      some (.throwValue (exception ArrayCopy.testProto h).1,(exception ArrayCopy.testProto h).2) := by
  have chosen : lookup deleteKey h handler = some (.normal (some trapId),h) := by
    rw [lookup,of_decide_eq_true installed]
    rfl
  apply Removal.abrupt (target:=source) (handler:=handler) (trap:=trapId) rfl rfl chosen
  change callTrap (.remove s) h trapId (.object handler)
    [.object source,.primitive (.text s)] = _
  rw [callTrap]
  have yes : Trap.result (.primitive (.text s)) (.remove s) = true := decide_eq_true rfl
  rw [yes]
  rfl
end JsProof.Test262.ArrayRangeAbrupt

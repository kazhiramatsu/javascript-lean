import Test262ArraySortDeleteOrdinary
import ObjectProxyDelete
import ObjectIntegrityCheck

/-!
A live proxy wraps an actually frozen Array whose only own
property is its length. Each trap performs fresh GetMethod on the
handler. The has and deleteProperty callbacks append keys to two
different ordinary arrays. The post-trap invariant is checked against
the frozen target by the shared proxy machinery.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortDelete
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Id (source arrayProto root control mapFn global)
open ArrayThis.Read (eq3 returned)
open ArrayThis (checkedField checked_get methodId)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArraySort.Abort (Allowed)
open TypedArrays.Order (Query)
open ArraySortPair (data)
open ArraySort (SortKey Keyer)
open Iteration
namespace Spy

def empty := Arrays.build (some arrayProto) 2 []
def holes := Integrity.protect .frozen empty
def checks := control
def deletions := IteratorCells.Id.expected
def spy := IteratorCells.Id.repeated
def handler := global
def hasTrap := ArrayCopy.numberId
def delTrap := ArrayCopy.speciesId
def getTrap := mapFn

def callbacks :=
  let o := plain.put (key "has") (.fresh (.object hasTrap))
  let o := o.put (key "get") (.fresh (.object getTrap))
  o.put (key "deleteProperty") (.fresh (.object delTrap))

def base :=
  let h := ArraySortHooks.initial.setNode source holes
  let h := (h.setNode handler callbacks).setNode spy plain
  h.setNode getTrap ArrayAt.fn

def world (xs ys : List Datum) :=
  (base.setNode checks (literal (xs.map some))).setNode deletions (literal (ys.map some))

def zero : Datum := .text (ascii "0")
def keys : List Datum := [zero,.text (ascii "1")]
def fresh := world [] []
def step1 := world [zero] []
def step2 := world keys []
def step3 := world keys [zero]
def finish := world keys keys

def link (_h : Memory) (i : ObjectId) : Proxies.Link :=
  if i = spy then .live source handler else .ordinary

def select (h : Memory) (i : ObjectId) (name : String) : Option (Outcome State (Option ObjectId)) := do
  let .object fn ← Indexed.read h i (key name) | none
  return (.normal (some fn),h)

def record (i : Nat) (h : Memory) (item : V) : Option Memory := do
  guard (checkedField h i (key "push") (.object ArrayEdge.pushId))
  let o ← h.node i
  let (n,true) ← Arrays.lengthOf o | none
  guard (decide (search h i (indexKey n) h.nodes.length = some none))
  Append.push h i [item]

def handle (deleting : Bool) : Proxies.Presence.Hooks State where
  link := link
  method h i := select h i (if deleting then "deleteProperty" else "has")
  call h fn self args := do
    guard (decide (fn = (if deleting then delTrap else hasTrap) ∧ self = .object handler))
    let [.object t,k] := args | none
    guard (decide (t = source))
    let u ← record (if deleting then deletions else checks) h k
    return (.normal (flag deleting),u)

def getHooks : Proxies.Hooks State :=
  {Proxies.inert with
    link := link
    lookup h i m :=
      if m = .read then (select h i "get").getD (.typeError,h) else (.typeError,h)
    read h fn self t k recv :=
      if fn = getTrap ∧ self = handler ∧ t = source ∧ recv = .object spy then
        if k = lengthKey then
          (Objects.get IteratorCells.invoke h t k (.object t) h.nodes.length).getD (.typeError,h)
        else
          let (e,u) := ArrayPrepare.exception ArrayCopy.testProto h
          (.throwValue e,u)
      else (.typeError,h)}

def lookup (h : Memory) (i : Nat) (k : Key) :=
  Proxies.get getHooks IteratorCells.invoke h i k (.object i)

def remove (h : Memory) (i : Nat) (k : Key) :=
  (Proxies.Removal.run (handle true) h i k).map ArrayBorrow.requireOK

def range : ArrayRange.Ops State :=
  let a := ArrayBorrow.ops
  let r := {a.edit.base with get := lookup,has := Proxies.Presence.run (handle false)}
  {a with edit := {a.edit with base := r,erase := remove,put := fun _ _ _ _ => none}}

def operations : ArraySort.Ops State where
  range := range
  comparison _ v := if v = .undef then some (some fun _ => none) else none

def plan : ArraySort.Plan := ⟨.sort,spy,spy,2,fun _ => none⟩
def request : ArraySort.Request := ⟨.sort,.object spy,.undef⟩

def Pushed (i : Nat) (h : Memory) (x : V) (t : Memory) :=
  ArraySortHooks.Reads h i (key "push") (.object ArrayEdge.pushId) ∧
  ∃ o n, h.node i = some o ∧ Arrays.lengthOf o = some (n,true) ∧
    Search h i (indexKey n) h.nodes.length none ∧ n+1 ≤ Arrays.maxLength ∧
    Append.Executes h (ArrayEnds.insert i n n [x]).script t

theorem pushed {i h x t} (ok : record i h x = some t) : Pushed i h x t := by
  obtain ⟨_,method,ok⟩ := unpack ok
  obtain ⟨o,node,ok⟩ := unpack ok
  obtain ⟨⟨n,w⟩,length,ok⟩ := unpack ok
  cases w with
  | false => cases ok
  | true =>
    obtain ⟨_,unused,push⟩ := unpack ok
    obtain ⟨_,_,node',length',small,ran⟩ := Append.plan push
    rw [node] at node'
    cases node'
    rw [length] at length'
    cases length'
    exact ⟨checked_get (guarded method),o,n,node,length,
      search_iff.mpr (of_decide_eq_true (guarded unused)),small,ran⟩

end Spy
end JsProof.Test262.ArraySortDelete

import Test262ArraySortHooksSetup

/-!
The trace itself is an Array. Its prototype chain is no longer
pristine. Before each push require the next index to be a miss on the
whole chain. Refuse to compress a push which could itself hit the
installed setter. Getter and setter calls check receiver and arity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortHooks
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
open IteratorCells.Id (objectCtor)
open Assignments (ascii)

def log (h : Memory) (s : Text) : Option Memory := do
  guard (checkedField h control (key "push") (.object pushId))
  let o ← h.node control
  let (n,true) ← Arrays.lengthOf o | none
  guard (decide (search h control (indexKey n) h.nodes.length = some none))
  Append.push h control [.primitive (.text s)]

def Logged (h : Memory) (s : Text) (t : Memory) :=
  Reads h control (key "push") (.object pushId) ∧
  ∃ o n, h.node control = some o ∧ Arrays.lengthOf o = some (n,true) ∧
    Search h control (indexKey n) h.nodes.length none ∧ n+1 ≤ Arrays.maxLength ∧
    Append.Executes h (ArrayEnds.insert control n n [.primitive (.text s)]).script t

theorem logged {h s t} (ok : log h s = some t) : Logged h s t := by
  obtain ⟨_,method,ok⟩ := unpack ok
  obtain ⟨o,node,ok⟩ := unpack ok
  obtain ⟨⟨n,w⟩,size,ok⟩ := unpack ok
  cases w with
  | false => cases ok
  | true =>
    obtain ⟨_,free,push⟩ := unpack ok
    obtain ⟨_,_,node',size',small,ran⟩ := Append.plan push
    rw [node] at node'
    cases node'
    rw [size] at size'
    cases size'
    exact ⟨checked_get (guarded method),o,n,node,size,
      search_iff.mpr (of_decide_eq_true (guarded free)),small,ran⟩

def Program.action (p : Program) (id : ObjectId) (self : V) (args : List V)
    (h : Memory) : Option (V × Memory) := do
  guard (decide (self = .object source))
  if id = getter then
    guard args.isEmpty
    return (.primitive p.read,← log h p.logged)
  guard (decide (id = setter))
  let [v] := args | none
  let s ← ObjectBox.text v
  return (.undef,← log h (p.introText ++ s))

def Program.calls (p : Program) : Calls State := fun id self args h =>
  match p.action id self args h with
  | none => ArrayCopy.unknown h
  | some (v,t) => (.normal v,t)

inductive Invoked (p : Program) (h : Memory) :
    ObjectId → V → List V → V → Memory → Prop
  | get : Logged h p.logged t →
      Invoked p h getter (.object source) [] (.primitive p.read) t
  | set : ObjectBox.text v = some s → Logged h (p.introText ++ s) t →
      Invoked p h setter (.object source) [v] .undef t

variable {p : Program} {h t : Memory} {id : ObjectId} {self v : V} {args : List V}

theorem action (ok : p.action id self args h = some (v,t)) : Invoked p h id self args v t := by
  obtain ⟨_,valid,rest⟩ := unpack ok
  obtain rfl := of_decide_eq_true (guarded valid)
  by_cases mode : id = getter
  · rw [ite_eq_left mode] at rest
    obtain ⟨_,noArgs,rest⟩ := unpack rest
    obtain ⟨_,wrote,finish⟩ := unpack rest
    cases finish
    subst id
    cases args with
    | nil => exact .get (logged wrote)
    | cons v tail => cases noArgs
  · rw [ite_eq_right mode] at rest
    obtain ⟨_,set,selected⟩ := unpack rest
    obtain rfl := of_decide_eq_true (guarded set)
    cases args with
    | nil => cases selected
    | cons a tail =>
      cases tail with
      | cons => cases selected
      | nil =>
        obtain ⟨s,convert,actionOK⟩ := unpack selected
        obtain ⟨_,wrote,finish⟩ := unpack actionOK
        cases finish
        exact .set convert (logged wrote)

theorem called (ok : p.calls id self args h = (.normal v,t)) : Invoked p h id self args v t := by
  rw [Program.calls] at ok
  cases rc : p.action id self args h with
  | none => rw [rc] at ok; cases ok
  | some pair =>
    obtain ⟨a,u⟩ := pair
    rw [rc] at ok
    cases ok
    exact action rc
end JsProof.Test262.ArraySortHooks

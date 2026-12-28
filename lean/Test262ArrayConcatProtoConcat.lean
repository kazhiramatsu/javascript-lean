import Test262ArrayConcatProtoEdit

/-!
Resolve each marked spread from the current prototype chain. A fresh
literal has only its own initial properties. Its identity differs from
the persistent object modified earlier in the Script.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatProto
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
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads defineId)
open Defaults (Formal arity)

def Item.result : Item → V
  | .subject => .object control
  | .atom x => .primitive x

def Check.want (c : Check) :=
  Arrays.build (some arrayProto) c.answer.length (c.answer.map fun x => some x.result)

def Check.start (c : Check) (h : Memory) :=
  let t := if c.reversed then (h.allocate c.want).2 else h
  t.setNode source (literal [])

def Check.endAt (c : Check) (h t : Memory) :=
  if c.reversed then (h.nodes.length,t) else t.allocate c.want

def prepare (kind : Kind) (h : Memory) : Option Literal → Option (Nat × Memory)
  | none => do
    guard (checkedField h global (key kind.name) (.object control))
    return (control,h)
  | some x => do
    guard (decide (x.kind = kind) && x.valid)
    guard (decide (control < h.nodes.length))
    return h.allocate (x.object [])

def Ready (kind : Kind) (h : Memory) (i : Nat) (t : Memory) : Option Literal → Prop
  | none => Reads h global (key kind.name) (.object control) ∧ i = control ∧ h = t
  | some x => x.kind = kind ∧ x.valid = true ∧ control < i ∧ h.node i = none ∧
      t.node i = some (x.object []) ∧ (i,t) = h.allocate (x.object [])

theorem prepared {kind h i t x} (ok : prepare kind h x = some (i,t)) : Ready kind h i t x := by
  cases x with
  | none =>
    obtain ⟨_,binding,ok⟩ := unpack ok
    cases ok
    exact ⟨checked_get (guarded binding),rfl,rfl⟩
  | some x =>
    obtain ⟨_,valid,ok⟩ := unpack ok
    obtain ⟨_,different,ok⟩ := unpack ok
    cases ok
    obtain ⟨label,accepted⟩ := Bool.and_eq_true_iff.mp (guarded valid)
    exact ⟨of_decide_eq_true label,accepted,of_decide_eq_true (guarded different),
      h.allocate_fresh (x.object []),h.node_allocate _,rfl⟩

def ops (i : Nat) :=
  ArrayConcatItems.build (fun h j =>
    if j = source then some (Completion.normal true,h)
    else if j = i then some (Completion.normal false,h) else none) ArrayCopy.inactive

theorem defaults {i : Nat} {h : Memory} (diff : i ≠ source)
    (unset : checkedField h i spreadKey .undef = true) :
    ArrayConcat.segment (ops i) h (.object i) = some (.normal (.item (.object i)),h) := by
  apply ArrayConcat.unspread
  have seen : (ops i).range.edit.base.get h i (.symbol (ops i).spreadSymbol) =
      some (.normal .undef,h) :=
    get_iff.mp (Indexed.get_data (of_decide_eq_true unset) ArrayCopy.inactive)
  rw [ArrayConcat.default_brand seen]
  change (if i = source then some (Completion.normal true,h)
    else if i = i then some (Completion.normal false,h) else none) = _
  rw [ite_eq_right diff,ite_eq_left rfl]

def Check.run (kind : Kind) (h : Memory) (c : Check) : Option Memory := do
  let start := c.start h
  guard (checkedField start source methodKey (.object methodId))
  let (i,u) ← prepare kind start c.fresh
  guard (decide (i ≠ source))
  let (.normal (.object j),t) ← ArrayConcat.invoke (ops i) u (.object source) [.object i] 15 | none
  let (k,z) := c.endAt h t
  guard (ArrayConcatItems.same z j k c.answer.length)
  return z

def Check.Holds (kind : Kind) (h z : Memory) (c : Check) :=
  let start := c.start h
  Reads start source methodKey (.object methodId) ∧
    ∃ i u j t n k, Ready kind start i u c.fresh ∧ i ≠ source ∧
      ArrayConcat.Executes (ops i) u (.object source) [.object i] (.normal (.object j),t) n ∧
      c.endAt h t = (k,z) ∧ ArrayConcatItems.Same z j k c.answer.length

theorem tested {kind h c z} (ok : Check.run kind h c = some z) : c.Holds kind h z := by
  obtain ⟨_,method,ok⟩ := unpack ok
  obtain ⟨⟨i,u⟩,arg,ok⟩ := unpack ok
  obtain ⟨_,diff,ok⟩ := unpack ok
  obtain ⟨⟨result,t⟩,ran,ok⟩ := unpack ok
  cases result with
  | normal v =>
    cases v with
    | object j =>
      obtain ⟨_,matchResult,ok⟩ := unpack ok
      cases ok
      obtain ⟨n,steps,_⟩ := ArrayConcat.invoke_iff.mp ran
      exact ⟨checked_get (guarded method),i,u,j,t,n,_,prepared arg,of_decide_eq_true (guarded diff),
        steps,rfl,ArrayConcatItems.compared (guarded matchResult)⟩
    | _ => cases ok
  | _ => cases ok
end JsProof.Test262.ArrayConcatProto

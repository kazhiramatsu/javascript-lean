import Test262ArrayConcatItemsArguments

/-!
A successful deletion leaves a hole without changing arguments length.
Installing an accessor removes parameter-map access at that index.
Only after that operation does ordinary assignment set the symbol flag.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatItems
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
open Arguments.Selection (duplicate linked)

def Change.edit (h : Memory) : Change → Option Memory
  | .none => some h
  | .erase i => do
    let (.normal true,t) ← Deletion.remove h control (indexKey i) | Option.none
    return t
  | .accessor i => Definition.apply h (.getterAt i)

def Change.Edited (h : Memory) (t : Memory) : Change → Prop
  | .none => t = h
  | .erase i => Deletion.Removed h control (indexKey i) (.normal true,t)
  | .accessor i => Definition.Applied h (.getterAt i) t

theorem edited {h t} {c : Change} (ok : c.edit h = some t) : c.Edited h t := by
  cases c with
  | none => exact (Option.some.inj ok).symm
  | erase i =>
    obtain ⟨⟨r,_⟩,removed,done⟩ := unpack ok
    cases r with
    | normal b => cases b <;> cases done; exact Deletion.remove_iff.mp removed
    | _ => cases done
  | accessor => exact applied ok

def Program.start (p : Program) : Option Memory := do
  guard (decide (p.values.length ≤ Arrays.maxLength))
  let u ← p.change.edit p.begin
  guard (checkedField u symbolCtor (key "isConcatSpreadable") (.symbol spread))
  let t ← setValue u control spreadKey (flag true)
  guard (checkedField t control spreadKey (flag true))
  guard (p.coherent t)
  return t

def Program.Start (p : Program) (t : Memory) :=
  p.values.length ≤ Arrays.maxLength ∧
    (∃ u, p.change.Edited p.begin u ∧
      Reads u symbolCtor (key "isConcatSpreadable") (.symbol spread) ∧
      Set IteratorCells.invoke u control spreadKey (flag true) (.object control)
        u.nodes.length (.normal true,t)) ∧
    ArrayConcat.spreadable ops t control = some (.normal true,t) ∧ p.Coherent t

theorem started {p : Program} {t} (ok : p.start = some t) : p.Start t := by
  obtain ⟨_,fit,ok⟩ := unpack ok
  obtain ⟨u,changed,ok⟩ := unpack ok
  obtain ⟨_,symbol,ok⟩ := unpack ok
  obtain ⟨_,set,ok⟩ := unpack ok
  obtain ⟨_,visible,ok⟩ := unpack ok
  obtain ⟨_,links,ok⟩ := unpack ok
  cases ok
  exact ⟨of_decide_eq_true (guarded fit),
    ⟨u,edited changed,checked_get (guarded symbol),assigned set⟩,
    spreadable (guarded visible),synchronized (guarded links)⟩

theorem detached {p : Program} {i : Nat} {h} (ok : p.Coherent h)
    (cut : p.change.cuts i = true) (lt : i < p.values.length) (strict : Bool) :
    ∃ o v, h.node control = some o ∧ Arguments.atIndex p.values i = some v ∧
      (Arguments.Binding.mk v (p.link strict i)).sync (o.own (indexKey i)) = ⟨v,false⟩ := by
  obtain ⟨o,node,each⟩ := ok
  obtain ⟨v,slot,effect⟩ := each strict i lt
  exact ⟨o,v,node,slot,by rw [effect,cut,Bool.not_true,Bool.and_false]⟩
end JsProof.Test262.ArrayConcatItems

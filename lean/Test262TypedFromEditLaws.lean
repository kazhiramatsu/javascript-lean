import Test262TypedFromEditRun

/-!
The successful checks imply ordinary method resolution, a completed
input initialization and the exact post-conversion [[Set]] operations.
The no-mapper initialization of a fresh typed source uses the dense
IteratorToList, allocation and Set path of §§23.2.5.1.4 and 23.2.2.1.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFromEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Capacity Witness)
open TypedStaticEdit (Image Painted Edited)
open TypedArrays.Static (Context Runs run End Ops)
open TypedArrays.Species (number)
open Iteration
open KeyedTable.Read (take word datum Reader)
open TypedCallback (Parts)
open IteratorResize.Read (nat)
open Assign (indexKey)
open TypedStaticGate (iteratorKey ordinary symbol)

open TypedStaticGate.Id (src ctor record iter next openIt typed fromFn list root customProto)

open TypedStaticEdit (Image)
variable {p : Program} {le : Bool} {q : Config} {h t : Memory} {i k : Nat} {v : V}

theorem committed (ok : put q le h i k v = some (.normal (),t)) :
    i = q.target ∧ ∃ x a, v = .primitive (.number x) ∧ t = saved h a k v ∧
      Painted h.extra.dest (q.layout le) k (.number x) a ∧
      ∀ hook fn, TypedArrayWrite.setIndexed hook fn (q.layout le) (h.extra.dest.state h)
        (indexKey k) v (.object i) = some (.normal true,a.state h) := by
  obtain ⟨_,id,rest⟩ := unpack ok
  have equal := of_decide_eq_true (guarded id)
  subst i
  cases v with
  | primitive d =>
    cases d with
    | number x =>
      obtain ⟨a,paint,last⟩ := unpack rest
      cases last
      have wrote := TypedStaticEdit.painted paint
      exact ⟨rfl,x,a,rfl,rfl,wrote,fun _ f => wrote.indexed rfl f⟩
    | _ => cases rest
  | _ => cases rest

inductive Prepared (p : Program) (le : Bool) : Image → Image → Prop
  | plain : p.src = .array → Prepared p le p.zero p.empty
  | built {z : End State} : p.src = .typed →
      Runs p.build.context (ops p.build le) (initial p.build p.empty p.empty) .start z →
      z.phase = .result → z.status = .normal (.object p.build.target) → z.heap.extra.bad = false →
      Prepared p le p.zero z.heap.extra.dest
  | copied {z : TypedArrays.Transfer.End State} : p.src = .same →
      (∀ fn : Calls State, Get fn (initial p.config p.zero p.empty) src (key "set") (.object src)
        (initial p.config p.zero p.empty).nodes.length
        (.normal (.object setFn),initial p.config p.zero p.empty)) →
      TypedArrays.Transfer.Runs (context p) (setup p le) (initial p.config p.zero p.empty) .start z →
      z.phase = .result → z.status = .normal → z.heap.extra.bad = false →
      Prepared p le z.heap.extra.dest p.empty

theorem prepared {a b : Image} (ok : prepare p le = some (a,b)) : Prepared p le a b := by
  rw [prepare] at ok
  cases src : p.src with
  | array =>
    rw [src] at ok
    cases ok
    exact .plain src
  | typed =>
    rw [src] at ok
    obtain ⟨z,ran,rest⟩ := unpack ok
    obtain ⟨_,checked,last⟩ := unpack rest
    obtain ⟨phase,status,bad⟩ := of_decide_eq_true (guarded checked)
    cases last
    exact .built src (TypedArrays.Static.sound ran) phase status bad
  | same =>
    rw [src] at ok
    obtain ⟨z,ran,rest⟩ := unpack ok
    obtain ⟨_,checked,last⟩ := unpack rest
    obtain ⟨phase,status,bad⟩ := of_decide_eq_true (guarded checked)
    cases last
    exact .copied src (fun f => set_lookup p _ _ f src) (TypedArrays.Transfer.sound ran)
      phase status bad

theorem changed_at {c : Change} {x : Number}
    (hit : x.strictEqual (.ofNat c.trigger) = true)
    (ok : changed c h x = some t) :
    Edited h.extra.dest c.next t.extra.dest ∧
      t.extra.events = .edited c.next::h.extra.events := by
  rw [changed,ite_eq_left hit] at ok
  obtain ⟨_,edit,done⟩ := unpack ok
  cases done
  exact ⟨TypedStaticEdit.edited edit,rfl⟩

theorem unchanged {c : Change} {x : Number}
    (miss : x.strictEqual (.ofNat c.trigger) = false) :
    changed c h x = some h := by
  rw [changed,miss]
  rfl
end JsProof.Test262.TypedFromEdit

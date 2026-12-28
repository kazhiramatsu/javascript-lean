import Test262IteratorActualsFrame

/-!
The parameter map is updated before OrdinarySet, in accord with
§10.4.4.4. Unmapped named writes change only the binding. Length
updates and integer indexed writes are independent ordinary writes
on an arguments object, unlike the corresponding Array operations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorActuals
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum)
open Iteration
open Indexed (Cursor)
open IteratorObjects (iteratorKey nextKey accepts)
open IteratorResult (doneKey valueKey)
open IteratorPlan (staticRead)
open StringScripts (World proto getter)
open BoxedBrand (link)
open IteratorIndexed (State Method initial invoke base layout move ordinary replace observe)
open Objects.Arguments (Binding visible)
open Assign (lengthKey indexKey)

def put (f : Frame) (k : Key) (v : V) : Option Frame := do
  let (.normal true,h) ← Objects.set getter f.heap f.receiver k v (.object f.receiver)
    f.heap.nodes.length | none
  return {f with state := replace f.state h}

theorem written {f k v t} (ok : put f k v = some t) :
    Objects.Set getter f.heap f.receiver k v (.object f.receiver) f.heap.nodes.length
      (.normal true,t.heap) ∧ t.params = f.params ∧ t.receiver = f.receiver ∧
      t.state.active.cursor = f.state.active.cursor := by
  obtain ⟨⟨exit,h⟩,ran,eq⟩ := unpack ok
  cases exit with
  | normal good =>
    cases good with
    | false => cases eq
    | true => cases eq;exact ⟨set_iff.mpr ran,rfl,rfl,rfl⟩
  | _ => cases eq

theorem replaced {h i k v d t} (ran : Write getter h k v (.object i) d (.normal true,t)) :
    ∃ o e c, h.node i = some o ∧ t.node i = some (o.put k (.data v true e c)) := by
  cases ran with
  | absent write | data write =>
    cases write with
    | replace hit => exact ⟨_,_,_,hit,Heap.node_setNode hit _⟩
    | create hit => exact ⟨_,true,true,hit,Heap.node_setNode hit _⟩

theorem stored {f k v t} (ok : put f k v = some t) :
    ∃ o e c, f.heap.node f.receiver = some o ∧
      t.heap.node t.receiver = some (o.put k (.data v true e c)) := by
  obtain ⟨⟨_,_,ran⟩,_,same,_⟩ := written ok
  rw [same]
  exact replaced ran

def assign (f : Frame) (i : Nat) (v : V) : Option Frame :=
  put {f with params := f.params.sync i v} (indexKey i) v

theorem assign_formal {f x v t} (ok : assign f (Formal.index x) v = some t) :
    t.params.atName x =
      if (f.params.atName x).linked then ⟨v,true⟩ else f.params.atName x := by
  have eq : t.params = f.params.sync x.index v := (written ok).2.1
  rw [eq,assigned]

theorem assign_frame {f i v t} (ok : assign f i v = some t)
    (small : i < Arrays.maxLength) :
    ∃ o u, f.heap.node f.receiver = some o ∧ t.heap.node t.receiver = some u ∧
      u.own lengthKey = o.own lengthKey ∧
      ∃ e c, u.own (indexKey i) = some (.data v true e c) := by
  obtain ⟨o,e,c,seen,after⟩ := stored ok
  exact ⟨_,_,seen,after,Objects.Arguments.index_frame _ _ _ small,_,_,Object.own_put ..⟩

def resize (f : Frame) (n : Number) := put f lengthKey (.primitive (.number n))

theorem resize_frame {f n t} (ok : resize f n = some t) :
    t.params = f.params ∧ t.state.active.cursor = f.state.active.cursor ∧
      ∃ o u, f.heap.node f.receiver = some o ∧ t.heap.node t.receiver = some u ∧
        ∀ i, i < Arrays.maxLength → u.own (indexKey i) = o.own (indexKey i) := by
  obtain ⟨_,_,_,seen,after⟩ := stored ok
  exact ⟨(written ok).2.1,(written ok).2.2.2,_,_,seen,after,Objects.Arguments.length_frame _ _⟩

def named (f : Frame) (x : Formal) (v : V) : Option Frame :=
  let changed := {f with params := f.params.set x v}
  if (f.params.atName x).linked then put changed (indexKey x.index) v
  else some changed

theorem named_link {f x v t} (ok : named f x v = some t)
    (linked : (f.params.atName x).linked = true) :
    (t.params.atName x).value = v ∧
      Objects.Set getter f.heap f.receiver (indexKey x.index) v (.object f.receiver)
        f.heap.nodes.length (.normal true,t.heap) := by
  rw [named,ite_eq_left linked] at ok
  obtain ⟨step,eq,_⟩ := written ok
  exact ⟨by rw [eq];exact (updated ..).1,step⟩

theorem named_separate {f x v} (split : (f.params.atName x).linked = false) :
    named f x v = some {f with params := f.params.set x v} := by
  rw [named,split]
  rfl

theorem mapped_reads {f : Frame} (ok : coherent f = true) (x : Formal)
    (live : (f.params.atName x).linked = true) {v}
    (seen : Indexed.read f.heap f.receiver (indexKey x.index) = some v) :
    v = (f.params.atName x).value := by
  obtain ⟨_,_,_,hit⟩ := materialized_read ok x live
  have eq := (Indexed.get_data seen getter).deterministic (hit getter)
  cases eq
  rfl

theorem stable {f : Frame} {n t} (done : f.state.active.cursor.source = none)
    (ok : resize f n = some t) :
    Indexed.next ordinary t.state.active =
      some (Indexed.finish layout t.state.active) := by
  apply Indexed.step_iff.mpr
  apply Indexed.Step.completed
  rw [(resize_frame ok).2.1,done]
end JsProof.Test262.IteratorActuals

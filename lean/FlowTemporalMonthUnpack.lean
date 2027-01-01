import FlowTemporalMonthIterator

/-!
The entries case destructures each pair by two inner pulls and performs
IteratorClose on normal binding completion. The receiver and both returned
values come from the iterator. A numeric loop head passes the value on.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthComposition
open Objects Objects.Temporal Objects.Temporal.CalendarYear TemporalMonth
open GeneratorMeta (V key str ascii)
open ArrayCallback (indexValue)
open TopLevel (Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : TemporalMonth.Realm} {p : TemporalMonth.Program}
  {strict era : Bool} {sys : Machine S} {row : Row} {i j k n m y a b tab : Nat}
  {ref : Option ObjectId} {e f d : Env} {o : Object} {x v : V}
variable {call : Calls S} {global : Object}
open Assign (indexKey)
variable {right left : V}
variable {tables : Tables}
open Iteration (Indexed.Cursor)
open Objects.Iteration Objects.Assignment


def close (hooks : Closing.Hooks S) (j : ObjectId) : Code S Unit :=
  .action (fun w => do
    let (.normal (),h) ← Closing.close hooks w.heap j (.normal ()) | none
    return ((),{w with heap := h})) "month pair IteratorClose failed"

theorem close_run {hooks : Closing.Hooks S}
    (h : Closing.Closed hooks w.heap j (.normal ()) (.normal (),w.heap)) :
    Trace (close hooks j) w () w := by
  rw [close,trace_iff,Flow.Runs.action_iff,Closing.close_iff.mpr h]
  rfl

def unpack (r : TemporalMonth.Realm) (p : TemporalMonth.Program) (ref : Option ObjectId)
    (v : V) (hooks : Closing.Hooks S) : Code S V :=
  if p.source.stringYear then
    match v,ref with
    | .object i,some target =>
      (openIterator r i).bind fun j =>
        (takeValue r i 0).bind fun name =>
          (takeValue r i 1).bind fun values =>
            seq (ensure (decide (values = .object target))) <|
              seq (close hooks j) (.done name)
    | _,_ => .blocked "month pair required"
  else .done v

def Packed (r : TemporalMonth.Realm) (p : TemporalMonth.Program) (row : Row) (tab : ObjectId)
    (ref : Option ObjectId) (w : World S) (x : V) (t : World S) :=
  Unpack r p row w x ref t ∧ Bound r p row t ref ∧ Link p row tab ref t ∧ w.extendsHeap t ∧
    ∀ hooks, Trace (unpack r p ref x hooks) w (yearAtom p row.year).value t

theorem entry_run (src : p.source = .entries) (tools : EntryTools r w)
    (atPair : Pair r w i (yearText row.year) (.object j)) (bound : Bound r p row w (some j))
    (tab : ObjectId) : ∃ t, Packed r p row tab (some j) w (.object i) t := by
  let a := w.push (iter r) none
  let b := pushResult r a (yearText row.year) false
  let t := pushResult r b (.object j) false
  let k := w.heap.nodes.length
  have before := w.push_preserves (iter r) none
  have one : Request r i 0 a (yearText row.year) b := pull (atPair.keep before) (by decide) rfl
  have two : Request r i 1 b (.object j) t :=
    pull ((atPair.keep before).keep one.2.2.2) (by decide) rfl
  have after := World.append one.2.2.2 two.2.2.2
  have total := World.append before after
  have node : t.heap.node k = some (iter r) := (after.2 _ _ (w.heap.node_allocate _)).1
  have enough : 4 ≤ t.heap.nodes.length := by
    have pos : 1 ≤ w.heap.nodes.length := Nat.lt_of_le_of_lt (Nat.zero_le _) (Heap.node_lt atPair)
    rw [show t.heap.nodes.length = b.heap.nodes.length+1 from TemporalMonth.count b _,
      show b.heap.nodes.length = a.heap.nodes.length+1 from TemporalMonth.count a _,
      show a.heap.nodes.length = w.heap.nodes.length+1 from TemporalMonth.count w _]
    exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ pos))
  have closed := missing_return (tools.keep total) node enough
  have start := opened tools atPair
  refine ⟨t,.entries src ⟨k,a,b,start,one,two,closed,total⟩,bound.keep total,?_,total,?_⟩
  · intro bad;rw [src] at bad;contradiction
  · intro hooks
    have flag : p.source.stringYear = true := by rw [src];rfl
    rw [unpack,ite_eq_left flag,yearAtom,ite_eq_left flag]
    exact bind_iff.mpr ⟨k,a,open_iff.mpr start,bind_iff.mpr ⟨_,b,take_run one,
      bind_iff.mpr ⟨_,t,take_run two,trace_iff.mpr (test_step.mpr ⟨decide_eq_true rfl,
        seq_iff.mpr ⟨t,trace_iff.mp (close_run (closed hooks)),.done⟩⟩)⟩⟩⟩

theorem unpack_run (tools : EntryTools r w) (atRow : RowAt r p row tab ref w x) :
    ∃ t, Packed r p row tab ref w x t := by
  cases atRow with
  | entry src eq pair bound =>
    cases eq
    exact entry_run src tools pair bound tab
  | number src bound link =>
    refine ⟨w,.number src,bound,link,w.unchanged,?_⟩
    intro hooks
    unfold unpack yearAtom
    rw [src]
    exact trace_iff.mpr .done

end JsProof.Test262.TemporalMonthComposition

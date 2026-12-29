import ObjectIteratorIndexedView

/-!
A dense region of an attached typed array can be traversed by all
three Array iterator kinds. Each request revalidates the view, advances
the cursor if live and allocates a result object. Entries allocate an
additional two-element array that survives the result allocation.
This specialization assumes no mutation or callbacks between requests.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Iter
open Values

open Iteration Indexed

inductive Row where
  | single (x : Datum)
  | pair (index : Nat) (x : Datum)
  deriving Repr, Lean.ToExpr, DecidableEq

def item (i : Nat) (x : Datum) : Indexed.Kind → Row
  | .key => .single (.number (.ofNat i))
  | .value => .single x
  | .entry => .pair i x

def rows (k : Indexed.Kind) (i : Nat) : List Datum → List Row
  | [] => []
  | x :: xs => item i x k :: rows k (i+1) xs

def Matches (cells : Cells) (i : Nat) : List Datum → Prop
  | [] => True
  | x :: xs => cells i = some (.primitive x) ∧ Matches cells (i+1) xs

variable {S : Type}

inductive Delivered (p : Layout) (h : Heap S) : Row → Answer S → Prop where
  | single (result : IteratorResult.Created h p.object (.primitive d) false out.1 out.2.heap) :
      Delivered p h (.single d) out
  | pair (fresh : h.node pid = none) (distinct : pid ≠ out.1)
      (present : out.2.heap.node pid = some (Indexed.pair p i (.primitive d)))
      (result : IteratorResult.Created (h.allocate (Indexed.pair p i (.primitive d))).2
        p.object (.object pid) false out.1 out.2.heap) :
      Delivered p h (.pair i d) out

def Extends (h t : Heap S) :=
  ∀ j o, h.node j = some o → t.node j = some o

theorem Delivered.preserved {p h row} {out : Answer S} (ok : Delivered p h row out) :
    Extends h out.2.heap := by
  cases ok with
  | single result => exact result.2.2.1
  | pair _ _ _ result =>
    exact fun j o stored => result.2.2.1 j o (Heap.allocate_preserves stored _)

inductive Trace (access : Heap S → Prop) (p : Layout) (wt : Witness) (cells : Cells) :
    World S → List Row → World S → Prop where
  | done (lookup : access w.heap) (call : viewNext p wt cells w = some (.normal out))
      (result : IteratorResult.Created w.heap p.object .undef true out.1 out.2.heap)
      (closed : out.2.cursor.source = none) : Trace access p wt cells w [] out.2
  | more (lookup : access w.heap) (call : viewNext p wt cells w = some (.normal out))
      (result : Delivered p w.heap row out)
      (tail : Trace access p wt cells out.2 xs u) : Trace access p wt cells w (row :: xs) u

variable {access : Heap S → Prop} {w u : World S} {p : Layout} {wt : Witness} {cells : Cells}

theorem one {n : Nat} {x : Datum} (live : w.cursor.source = some wt.id)
    (size : wt.length = some n) (bound : n ≤ ArraySearch.limit)
    (before : w.cursor.index < n)
    (hit : cells w.cursor.index = some (.primitive x)) :
    ∃ out, viewNext p wt cells w = some (.normal out) ∧
      Delivered p w.heap (item w.cursor.index x w.cursor.kind) out ∧
      out.2.cursor = (advance w w.cursor.index).cursor := by
  let q := advance w w.cursor.index
  have measured := view_measured (p:=p) (w:=w) (cells:=cells) size
  have read : (fromView p wt cells).element q wt.id w.cursor.index =
      some (.primitive x,q) := by
    dsimp only [fromView]
    rw [ite_eq_left rfl,hit]
    rfl
  cases kind : w.cursor.kind with
  | key =>
    exact ⟨_,(view_normal live (view_valid size)).mpr
      (key_effect kind live measured before bound),.single (IteratorResult.created _ _ _ _),rfl⟩
  | value =>
    refine ⟨emit p q (.primitive x) false,(view_normal live (view_valid size)).mpr
      (.emit live measured bound before ?_),.single (IteratorResult.created _ _ _ _),rfl⟩
    rw [kind]
    exact .value read
  | entry =>
    let a := pack p w.cursor.index (.primitive x) q
    refine ⟨emit p a.2 a.1 false,(view_normal live (view_valid size)).mpr
      (.emit live measured bound before ?_),?_,rfl⟩
    · rw [kind]
      exact .entry read
    obtain ⟨i,name,distinct,present⟩ := distinct_pair p w.cursor.index (.primitive x) q
    change a.1 = .object i at name
    have result := (emitted p a.2 a.1 false).2
    refine .pair (pid := i) ?_ distinct present ?_
    · have eq : q.heap.nodes.length = i := Value.object.inj name
      rw [← eq]
      exact q.heap.allocate_fresh (Indexed.pair p w.cursor.index (.primitive x))
    · exact name ▸ result

theorem traversed (xs : List Datum)
    (lookup : ∀ t, Extends w.heap t → access t) (live : w.cursor.source = some wt.id)
    (size : wt.length = some (w.cursor.index + xs.length))
    (bound : w.cursor.index + xs.length ≤ ArraySearch.limit)
    (source : Matches cells w.cursor.index xs) :
    ∃ u, Trace access p wt cells w (rows w.cursor.kind w.cursor.index xs) u := by
  induction xs generalizing w with
  | nil =>
    exact ⟨_,.done (lookup _ (fun _ _ h => h)) ((view_normal live (view_valid size)).mpr
      (.exhausted live (view_measured size) bound (Nat.le_refl _)))
      (IteratorResult.created _ _ _ _) rfl⟩
  | cons x xs ih =>
    obtain ⟨hit,tail⟩ := source
    rw [List.length_cons,Nat.add_comm xs.length 1,← Nat.add_assoc] at size bound
    obtain ⟨out,call,result,cursor⟩ := one (p:=p) live size bound
      (Nat.le_add_right _ _) hit
    have src : out.2.cursor.source = some wt.id := by rw [cursor];exact live
    have len : out.2.cursor.index = w.cursor.index + 1 := by rw [cursor];rfl
    have kind : out.2.cursor.kind = w.cursor.kind := by rw [cursor];rfl
    rw [← len] at size bound tail
    obtain ⟨u,rest⟩ := ih (fun t keep =>
      lookup t (fun j o h => keep j o (result.preserved j o h))) src size bound tail
    rw [len,kind] at rest
    exact ⟨u,.more (lookup _ (fun _ _ h => h)) call result rest⟩

theorem Trace.finished {xs : List Row} (trace : Trace access p wt cells w xs u) :
    u.cursor.source = none := by
  induction trace with
  | done _ _ _ closed => exact closed
  | more _ _ _ _ ih => exact ih

theorem Trace.stays_closed {xs : List Row} (trace : Trace access p wt cells w xs u)
    (replacement : Witness) (newCells : Cells) :
    viewNext p replacement newCells u = some (.normal (finish p u)) :=
  view_closed trace.finished p replacement newCells

end JsProof.Objects.TypedArrays.Iter

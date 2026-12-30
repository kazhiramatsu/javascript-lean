import Test262TemporalLunarDeltaRealm

/-!
The inner literals are allocated in source order. The outer record
maps each plural unit name to a fresh tuple. All four objects survive
later allocations, including the unused result bag.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarDelta
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open Objects.Temporal.Civil.Shift (Amount)
open Objects.Temporal.Options (Measure)
open TemporalMerge (Params)
open TemporalDistance (Host)
open TemporalBoundary (Span NewSpan newSpan)
open GeneratorMeta (ascii)
open Objects.Intl

def numeric (n : Int) : Objects.Value := .primitive (.number (.ofInt n))

def present (key : String) (v : Option α) (toValue : α → Objects.Value) : Enumerate.Fields :=
  match v with
  | some x => [(ascii key,toValue x)]
  | none => []

def dateFields (b : Civil.Fields) : Enumerate.Fields :=
  present "year" b.year numeric ++ present "month" b.month (fun n => numeric n) ++
    present "monthCode" b.monthCode (fun c => .primitive (.text (ascii c.text))) ++
    present "day" b.day (fun n => numeric n)

def durationFields (d : Amount) : Enumerate.Fields :=
  [("years",d.years),("months",d.months),("weeks",d.weeks),("days",d.days)].filterMap
    fun (s,n) => if n = 0 then none else some (ascii s,numeric n)

def pointers (i : ObjectId) : Enumerate.Fields :=
  [(ascii "duration",.object i),(ascii "result",.object (i+1)),(ascii "startDate",.object (i+2))]

def entries : List Row → ObjectId → Enumerate.Fields
  | [],_ => []
  | r::rs,i => (key r,.object (i+3))::entries rs (i+4)

def room (r : Row) :=
  TagOrder.ordinary (durationFields r.amount) && TagOrder.ordinary (dateFields r.unused) &&
    TagOrder.ordinary (dateFields r.start) && Options.unitName (key r) == some r.largest

theorem names (xs : List Row) (i : ObjectId) :
    (entries xs i).map Prod.fst = xs.map key := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => rw [entries,List.map_cons,List.map_cons,ih]

theorem ordinary (xs : List Row) (i j : ObjectId) :
    TagOrder.ordinary (entries xs i) = TagOrder.ordinary (entries xs j) := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    rw [entries,entries,TagOrder.ordinary,TagOrder.ordinary,names,names,ih (i+4) (j+4)]

variable {S : Type} {w t : World S} {h : Heap S} {i : ObjectId} {r : Host} {xs : List Row}

def bag (r : Host) := TagOrder.table (some r.objectProto)

structure Here (r : Host) (h : Heap S) (x : Row) (i : ObjectId) : Prop where
  duration : h.node i = some (bag r (durationFields x.amount))
  result : h.node (i+1) = some (bag r (dateFields x.unused))
  start : h.node (i+2) = some (bag r (dateFields x.start))
  tuple : h.node (i+3) = some (bag r (pointers i))

inductive Present (r : Host) (h : Heap S) : List Row → ObjectId → Prop where
  | done {i : ObjectId} : Present r h [] i
  | more {x : Row} {i : ObjectId} {xs : List Row} : Here r h x i → Present r h xs (i+4) → Present r h (x::xs) i

def Preserves (h t : Heap S) := ∀ j o, h.node j = some o → t.node j = some o

theorem Here.keep {x : Row} (a : Here r h x i) {b : Heap S} (ex : Preserves h b) :
    Here r b x i :=
  ⟨ex _ _ a.duration,ex _ _ a.result,ex _ _ a.start,ex _ _ a.tuple⟩

theorem Present.keep (a : Present r h xs i) {b : Heap S} (ex : Preserves h b) :
    Present r b xs i := by
  induction a with
  | done => exact .done
  | more head _ ih => exact .more (head.keep ex) ih

theorem allocate (r : Host) (w : World S) (x : Row) :
    ∃ t : World S, Here r t.heap x w.heap.nodes.length ∧ w.extendsHeap t ∧
      t.heap.nodes.length = w.heap.nodes.length + 4 := by
  let a := w.push (bag r (durationFields x.amount)) none
  let b := a.push (bag r (dateFields x.unused)) none
  let c := b.push (bag r (dateFields x.start)) none
  let d := c.push (bag r (pointers w.heap.nodes.length)) none
  have len (u : World S) (xs : Enumerate.Fields) :
      (u.push (bag r xs) none).heap.nodes.length = u.heap.nodes.length + 1 := by
    change (u.heap.nodes ++ [_]).length = _
    rw [List.length_append]
    rfl
  have ha : a.heap.nodes.length = w.heap.nodes.length + 1 := len w _
  have hb : b.heap.nodes.length = w.heap.nodes.length + 2 := by
    change (a.push _ _).heap.nodes.length = _
    rw [len,ha]
  have hc : c.heap.nodes.length = w.heap.nodes.length + 3 := by
    change (b.push _ _).heap.nodes.length = _
    rw [len,hb]
  have wa : w.extendsHeap a := World.push_preserves ..
  have ab : a.extendsHeap b := World.push_preserves ..
  have bc : b.extendsHeap c := World.push_preserves ..
  have cd : c.extendsHeap d := World.push_preserves ..
  have bd := World.append bc cd
  have ad := World.append ab bd
  refine ⟨d,⟨?_,?_,?_,?_⟩,World.append wa ad,?_⟩
  · exact (ad.2 _ _ (w.heap.node_allocate _)).1
  · rw [← ha]
    exact (bd.2 _ _ (a.heap.node_allocate _)).1
  · rw [← hb]
    exact (cd.2 _ _ (b.heap.node_allocate _)).1
  · rw [← hc]
    exact c.heap.node_allocate _
  · change (c.push _ _).heap.nodes.length = _
    rw [len,hc]

end JsProof.Test262.TemporalLunarDelta

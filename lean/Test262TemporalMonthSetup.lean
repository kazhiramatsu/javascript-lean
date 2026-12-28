import Test262TemporalMonthLiteral

/-!
Replay the actual initializers, including which identifier holds a
string and which holds a number. A fully evaluated source expression
yields a dense two-element Array and retains both row bindings.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.TemporalMonth
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open TemporalYear (Table)
open ArrayCallback (indexValue)
open Enumerate (create)
open Assign (indexKey)
variable {S : Type} {w u t : World S} {r : Realm} {p : Program}

def AddRow (r : Realm) (row : Row) (w : World S) (i : ObjectId) (u : World S) :=
  create (factory r) w.heap (row.cells.map indexValue) = some (i,u.heap)

def Literal (r : Realm) (p : Program) (w : World S) (i a b : ObjectId) (t : World S) :=
  ∃ h u v z : World S, w.heap.allocate (empty r) = (i,h.heap) ∧
    AddRow r p.a h a u ∧
    define u.heap i (indexKey p.a.year) (.object a) = some v.heap ∧
    AddRow r p.b v b z ∧
    define z.heap i (indexKey p.b.year) (.object b) = some t.heap

theorem count (w : World S) (o : Object) :
    (w.push o none).heap.nodes.length = w.heap.nodes.length + 1 := by
  change (w.heap.nodes ++ [o]).length = _
  rw [List.length_append]
  rfl

theorem literal (r : Realm) (ok : Bounds p) (w : World S) :
    let i := w.heap.nodes.length
    let a := i+1
    let b := i+2
    let o := table r p a b
    let t := Rows (w.push o none) r p
    Literal r p w i a b t ∧ w.extendsHeap t ∧ t.heap.node i = some o ∧
    Table t r.arrayProto a p.a.cells ∧ Table t r.arrayProto b p.b.cells := by
  let a := w.heap.nodes.length+1
  let b := w.heap.nodes.length+2
  let h := w.push (empty r) none
  let u := h.push (cells r p.a) none
  let v := (w.push (singleton r p a) none).push (cells r p.a) none
  let z := v.push (cells r p.b) none
  let o := table r p a b
  obtain ⟨e,x,y⟩ := rows (w.push o none) r p
  have left := array r h ok.2.2.1.1
  have right := array r v ok.2.2.2.1
  have ca : h.heap.nodes.length = a := count w _
  have cb : v.heap.nodes.length = b := (count _ _).trans (congrArg (·+1) (count w _))
  rw [ca] at left
  rw [cb] at right
  rw [count] at x y
  exact ⟨⟨h,u,v,z,rfl,left,first w r p a,right,second w r a b ok⟩,
    World.append (w.push_preserves o none) e,(e.2 _ _ (w.heap.node_allocate o)).1,x,y⟩

def Numbers (r : Realm) (p : Program) (w : World S) (i : ObjectId) (t : World S) :=
  create (factory r) w.heap [indexValue p.a.year,indexValue p.b.year] = some (i,t.heap)

inductive Setup (r : Realm) (p : Program) (w : World S) (i : ObjectId) (t : World S) : Prop where
  | entries {j a b u x y} : p.source = .entries →
      Literal r p w j a b u → Entries r p u j a b i x y t → Setup r p w i t
  | computed {u v a b} : p.source = .computed →
      AddRow r p.a w a u → AddRow r p.b u b v →
      Writes v (empty r) (indexKey p.a.year) (.object a) →
      Writes v (singleton r p a) (indexKey p.b.year) (.object b) →
      Numbers r p (v.push (table r p a b) none) i t → Setup r p w i t
  | simple {d x y z} : p.source = .condition d x y z →
      Numbers r p w i t → Setup r p w i t

structure Ready (r : Realm) (p : Program) (w : World S) (i : ObjectId)
    (x y : Objects.Value) (t : World S) : Prop where
  init : Setup r p w i t
  iterable : Pair r t i x y
  left : Argument r p p.a t x
  right : Argument r p p.b t y
  kept : w.extendsHeap t

theorem ready (live : Live r p w) (ok : Bounds p) :
    ∃ i x y t, Ready r p w i x y t := by
  cases src : p.source with
  | entries =>
    obtain ⟨lit,e,data,x,y⟩ := literal r ok w
    obtain ⟨i,j,k,t,items⟩ := entries (live.keep e) ok data
    obtain ⟨read,run,a,b,outer,g⟩ := items
    exact ⟨i,_,_,t,.mk (.entries src lit ⟨read,run,a,b,outer,g⟩) outer
      (.entries src a (.entry src (g.2 _ _ x).1))
      (.entries src b (.entry src (g.2 _ _ y).1)) (World.append e g)⟩
  | computed =>
    let a := w.heap.nodes.length
    let b := w.heap.nodes.length+1
    let u := w.push (cells r p.a) none
    let v := Rows w r p
    let o := table r p a b
    let z := v.push o none
    obtain ⟨e,x,y⟩ := rows w r p
    have defB := array r u ok.2.2.2.1
    rw [show u.heap.nodes.length = b from count w _] at defB
    have writes := computed (live.keep e) ok a b
    obtain ⟨i,t,nums,arr,g⟩ := new_pair r z (indexValue p.a.year) (indexValue p.b.year)
    have keep := World.append (v.push_preserves o none) g
    have hit : t.heap.node v.heap.nodes.length = some o := (g.2 _ _ (v.heap.node_allocate o)).1
    have keys := layout r a b ok
    have num : p.source.stringYear = false := by rw [src]; rfl
    exact ⟨i,_,_,t,.mk (.computed (u:=u) (v:=v) src (array r w ok.2.2.1.1) defB
        writes.1 writes.2 nums) arr
      (.number num (.computed src hit keys.left (keep.2 _ _ x).1))
      (.number num (.computed src hit keys.right (keep.2 _ _ y).1)) (World.append e keep)⟩
  | condition d x y z =>
    obtain ⟨i,t,nums,arr,e⟩ := new_pair r w (indexValue p.a.year) (indexValue p.b.year)
    have num : p.source.stringYear = false := by rw [src]; rfl
    exact ⟨i,_,_,t,.mk (.simple src nums) arr
      (.number num (.choice src)) (.number num (.choice src)) e⟩

end JsProof.Test262.TemporalMonth

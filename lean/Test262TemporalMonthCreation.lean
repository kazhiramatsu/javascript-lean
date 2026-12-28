import Test262TemporalMonthRealm

/-!
The day field is 1. For a non-ISO PlainYearMonth it is supplied by
CalendarYearMonthFromFields. Retain the actual ISO reference day even if
its ISO month differs from the requested calendar month.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.TemporalMonth
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open GeneratorMeta (key str)
open TemporalYear (value)
open CalendarMonth (payload First)
variable {S : Type} {w t : World S} {r : Realm} {p : Program}
  {y m n i : Nat}

def Program.atMonth (p : Program) (y m : Nat) :=
  payload p.calendar p.kind y (m - 1)

structure Construct (strict : Bool) (r : Realm) (p : Program) (y m n : Nat)
    (w : World S) (i : ObjectId) (t : World S) : Prop where
  lookup : TemporalBuiltin.Resolved strict w.heap r.root r.fn p.target
  allocation : ∃ j u, TemporalTypes.Made r.base w (bag p y m) j u ∧ Prepared u j p y m ∧
    World.create u r.prototype (p.atMonth y m) = some (i,t) ∧
    World.Created u r.prototype (p.atMonth y m) i t
  admissible : CalendarMonth.valid p.calendar p.kind y (m-1) = true
  first : First p.calendar p.kind y (m-1) n (p.atMonth y m)
  preserved : w.extendsHeap t

theorem construct (strict : Bool) (h : Live r p w) (small : y < Arrays.maxLength)
    (lo : 0 < m) (hi : m ≤ 2^53) (ok : CalendarMonth.valid p.calendar p.kind y (m-1) = true)
    (hit : CalendarMonth.width (p.calendar.widths y) (m-1) = some n) (pos : 0 < n) :
    ∃ i t, Construct strict r p y m n w i t := by
  obtain ⟨j,u,alloc,obj,e⟩ := TemporalTypes.made r.base w (bag p y m)
  have ready := CalendarMonth.first ok hit pos
  obtain ⟨i,t,made,state⟩ := World.created u r.prototype ready.valid
  refine ⟨i,t,h.lookup strict,⟨j,u,alloc,?_,made,state⟩,ok,ready,
    World.append e state.2.2.2.2.2.2⟩
  exact prepare obj (h.keep e).clean small lo hi

def ResultAt (r : Realm) (p : Program) (t : World S) (i : ObjectId) (n : Nat) :=
  let out := value (.num n)
  (∀ call : Calls S, call r.getter (.object i) [] t.heap = (.normal out,t.heap) →
    Get call t.heap i (key "daysInMonth") (.object i) 2 (.normal out,t.heap)) ∧
  enter t.slots (.require p.kind.family) (.object i) [] t.heap
    (fun _ _ h => some (.normal out,h)) = some (.normal out,t.heap) ∧
  ∃ v, t.internal i = some v ∧ v.family = p.kind.family ∧
    ∀ z, CalendarMonth.Observed p.calendar v z ↔ z = n

theorem result_at {strict : Bool} (live : Live r p w) (made : Construct strict r p y m n w i t) :
    ResultAt r p t i n := by
  obtain ⟨j,u,_,_,_,state⟩ := made.allocation
  have family := made.first.kind
  obtain ⟨_,_,node,slot,brand,_⟩ := state
  rw [family] at node brand
  refine ⟨?_,accepted brand _ _ _,_,slot,family,CalendarMonth.getter made.first⟩
  intro call eq
  obtain ⟨proto,parent,own⟩ := (live.keep made.preserved).field
  refine ⟨_,Search.parent node rfl rfl (.own parent own),?_⟩
  rw [← eq]
  exact Objects.Read.getter

end JsProof.Test262.TemporalMonth

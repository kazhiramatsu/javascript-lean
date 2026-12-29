import Test262TemporalMonthBinding

/-!
The three heads bind a decimal string and a row array, a numeric year
with a computed property access, or a numeric year with no table.
Destructuring and conditional evaluation are disjoint execution paths.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.TemporalMonth
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open TemporalYear (Table)
open ArrayCallback (indexValue)
open Assign (indexKey)
variable {S : Type} {w t : World S} {r : Realm} {p : Program}
  {row : Row} {x : Objects.Value}

-- The index identifies a retained row array. Conditional assertions
-- have no array. No lookups are performed in the absent case.
inductive Bound (r : Realm) (p : Program) (row : Row) (w : World S) :
    Option ObjectId → Prop where
  | entry {j} : p.source = .entries → Table w r.arrayProto j row.cells →
      Bound r p row w (some j)
  | computed {i j o} : p.source = .computed → w.heap.node i = some o →
      o.own (indexKey row.year) = some (.fresh (.object j)) →
      Table w r.arrayProto j row.cells → Bound r p row w (some j)
  | choice {d a b c} : p.source = .condition d a b c → Bound r p row w none

theorem Bound.keep {id} (h : Bound r p row w id) (e : w.extendsHeap t) :
    Bound r p row t id := by
  cases h with
  | entry src array => exact .entry src (e.2 _ _ array).1
  | computed src data owns array => exact .computed src (e.2 _ _ data).1 owns (e.2 _ _ array).1
  | choice src => exact .choice src

inductive Argument (r : Realm) (p : Program) (row : Row) (w : World S) :
    Objects.Value → Prop where
  | entries {i j} : p.source = .entries → Pair r w i (yearText row.year) (.object j) →
      Bound r p row w (some j) → Argument r p row w (.object i)
  | number {id} : p.source.stringYear = false → Bound r p row w id →
      Argument r p row w (indexValue row.year)

theorem Argument.keep (h : Argument r p row w x) (e : w.extendsHeap t) :
    Argument r p row t x := by
  cases h with
  | entries src arr bound => exact .entries src (arr.keep e) (bound.keep e)
  | number src bound => exact .number src (bound.keep e)

inductive Unpack (r : Realm) (p : Program) (row : Row) (w : World S) :
    Objects.Value → Option ObjectId → World S → Prop where
  | entries {i j : ObjectId} {t : World S} : p.source = .entries →
      Destructure r w i (yearText row.year) (.object j) t →
      Unpack r p row w (.object i) (some j) t
  | number {id} : p.source.stringYear = false → Unpack r p row w (indexValue row.year) id w

theorem unpack (live : Live r p w) (arg : Argument r p row w x) :
    ∃ id t, Unpack r p row w x id t ∧ Bound r p row t id ∧ w.extendsHeap t := by
  cases arg with
  | entries src arr bound =>
    obtain ⟨u,ran⟩ := destructure live.tools arr
    have e : w.extendsHeap u := by
      obtain ⟨_,_,_,_,_,_,_,e⟩ := ran
      exact e
    exact ⟨_,_,.entries src ran,bound.keep e,e⟩
  | number src bound => exact ⟨_,_,.number src,bound,w.unchanged⟩

def Length (r : Realm) (p : Program) (row : Row) (w : World S) (id : Option ObjectId) :=
  Bound r p row w id ∧ (p.limit = none → ∃ j, id = some j ∧
    ∀ call, Get call w.heap j Assign.lengthKey (.object j) 1
      (.normal (indexValue (p.stop row)),w.heap))

theorem length {id} (ok : Shape p) (h : Bound r p row w id) :
    Length r p row w id := by
  refine ⟨h,?_⟩
  intro byLength
  cases h with
  | entry src arr =>
    refine ⟨_,rfl,fun _ => ⟨some ⟨_,.data (indexValue (p.stop row)) true false false⟩,.own arr ?_,.data⟩⟩
    rw [Program.stop,byLength,Option.getD_none,← List.length_map (f:=indexValue) (as:=row.cells)]
    rfl
  | computed src _ _ _ | choice src =>
    rw [Shape,src,byLength] at ok
    simp at ok

end JsProof.Test262.TemporalMonth

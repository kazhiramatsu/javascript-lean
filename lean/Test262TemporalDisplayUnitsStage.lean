import Test262TemporalDisplayUnitsRead

/-!
Allocate every nested row before entering the function. Subsequent reads of the two columns retain the exact references in the outer array. Later option objects cannot replace these entries.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayUnits
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live Ready)
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Bag Pristine)
open TemporalStringPrecision (Query Saved Observed Bound bound site settings)
open Objects.Temporal.Options (Field Measure)
open Objects.Temporal.StringPrecision (Setting printValue displayDuration Printed)
open TemporalDisplayPlural (Built build supported str compute query answer)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open GeneratorMeta (key V ascii)
variable {v : Payload} {s x y : Text} {xs : List Text} {f : Family} {u : Measure}
variable {cfg : Setting}
variable {S : Type} {r : Realm} {fn i j k m n off a : ObjectId} {w t z h : World S}
variable {strict : Bool} {row : Row} {table : Table} {rows : List Row} {p : Program}
variable {vs : List V} {val : V} {b : World S}

def cells (row : Row) := [str row.unit,str row.expected]

def Created (r : Realm) (row : Row) (w : World S) (val : V) (t : World S) :=
  ∃ j, TemporalTypes.Literal r w (cells row) j t ∧ val = .object j

def Visible (w : World S) (row : Row) (val : V) :=
  ∃ j, val = .object j ∧ Available w j 2 0 (cells row)

theorem Visible.keep (old : Visible w row val) (ext : w.extendsHeap t) :
    Visible t row val := by
  obtain ⟨j,same,ready⟩ := old
  exact ⟨j,same,ready.later ext⟩

theorem createRow (r : Realm) (w : World S) (row : Row) :
    ∃ v t, Created r row w v t ∧ Visible t row v ∧ w.extendsHeap t := by
  obtain ⟨j,t,lit,ready,ext⟩ := TemporalTypes.literal r w (vs := cells row)
    (by change 2 ≤ Arrays.maxLength; decide)
  exact ⟨_,_,⟨_,lit,rfl⟩,⟨_,rfl,ready⟩,ext⟩

inductive Rows (r : Realm) : World S → List Row → List V → World S → Prop where
  | done {w : World S} : Rows r w [] [] w
  | next {w u t : World S} {row : Row} {v : V} {ns : List Row} {vs : List V} :
      Created r row w v u → Rows r u ns vs t → Rows r w (row::ns) (v::vs) t

inductive Staged (w : World S) : List Row → List V → Prop where
  | done : Staged w [] []
  | next {row : Row} {v : V} {ns : List Row} {vs : List V} :
      Visible w row v → Staged w ns vs → Staged w (row::ns) (v::vs)

theorem Staged.keep (h : Staged w ns vs) (ex : w.extendsHeap t) : Staged t ns vs := by
  induction h with
  | done => exact .done
  | next ready _ ih => exact .next (ready.keep ex) ih

theorem createTable (r : Realm) (w : World S) (ns : List Row) :
    ∃ vs t, Rows r w ns vs t ∧ Staged t ns vs ∧ vs.length = ns.length ∧ w.extendsHeap t := by
  induction ns generalizing w with
  | nil => exact ⟨[],w,.done,.done,rfl,World.unchanged _⟩
  | cons row ns ih =>
    obtain ⟨v,u,created,ready,wu⟩ := createRow r w row
    obtain ⟨vs,t,rest,tail,size,ut⟩ := ih u
    exact ⟨v::vs,t,.next created rest,.next (ready.keep ut) tail,
      congrArg Nat.succ size,World.append wu ut⟩

end JsProof.Test262.TemporalDisplayUnits

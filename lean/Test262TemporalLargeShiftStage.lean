import Test262TemporalLargeShiftSyntax

/-!
Build each ordinary record, its two-element array and all later rows
before beginning iteration. Existing cells retain their identities and
records remain unbranded as new objects are allocated.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLargeShift
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take Reader word string arrow)
open TemporalInvalid (Realm Live Site Ready Caught)
open TemporalTypes (Bag Stored Available Clean duration validDuration negateDuration)
open TemporalStringPrecision (Bound bound Saved)
open GeneratorMeta (key ascii V)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
variable {S : Type} {r : Realm} {i j k m n off a : ObjectId} {w t z h u : World S}
variable {strict sub : Bool} {row : Row} {ns rows : List Row} {p : Program}
variable {vs : List V} {val : V} {v : Payload}

def cells (row : Row) (i : ObjectId) : List V := [.object i,TemporalInvalid.text row.label]

def Created (r : Realm) (row : Row) (w : World S) (val : V) (t : World S) :=
  ∃ i h j, TemporalTypes.Made r w row.fields i h ∧
    TemporalTypes.Literal r h (cells row i) j t ∧ val = .object j

def Visible (r : Realm) (w : World S) (row : Row) (val : V) :=
  ∃ i j, val = .object j ∧ Stored r row.fields i w ∧ Available w j 2 0 (cells row i)

theorem Visible.keep (old : Visible r w row val) (ext : w.extendsHeap t) :
    Visible r t row val := by
  obtain ⟨i,j,same,record,ready⟩ := old
  exact ⟨i,j,same,record.preserved ext,ready.later ext⟩

theorem createRow (r : Realm) (w : World S) (row : Row) :
    ∃ v t, Created r row w v t ∧ Visible r t row v ∧ w.extendsHeap t := by
  obtain ⟨i,h,made,record,wh⟩ := TemporalTypes.made r w row.fields
  obtain ⟨j,t,lit,ready,ext⟩ := TemporalTypes.literal r h (vs := cells row i)
    (by change 2 ≤ Arrays.maxLength; decide)
  exact ⟨_,_,⟨i,h,j,made,lit,rfl⟩,⟨i,j,rfl,record.preserved ext,ready⟩,World.append wh ext⟩

inductive Rows (r : Realm) : World S → List Row → List V → World S → Prop where
  | done {w : World S} : Rows r w [] [] w
  | next {w u t : World S} {row : Row} {v : V} {ns : List Row} {vs : List V} :
      Created r row w v u → Rows r u ns vs t → Rows r w (row::ns) (v::vs) t

inductive Staged (r : Realm) (w : World S) : List Row → List V → Prop where
  | done : Staged r w [] []
  | next {row : Row} {v : V} {ns : List Row} {vs : List V} :
      Visible r w row v → Staged r w ns vs → Staged r w (row::ns) (v::vs)

theorem Staged.keep (h : Staged r w ns vs) (ex : w.extendsHeap t) : Staged r t ns vs := by
  induction h with
  | done => exact .done
  | next ready _ ih => exact .next (ready.keep ex) ih

theorem createTable (r : Realm) (w : World S) (ns : List Row) :
    ∃ vs t, Rows r w ns vs t ∧ Staged r t ns vs ∧ vs.length = ns.length ∧ w.extendsHeap t := by
  induction ns generalizing w with
  | nil => exact ⟨[],w,.done,.done,rfl,World.unchanged _⟩
  | cons row ns ih =>
    obtain ⟨v,u,created,ready,wu⟩ := createRow r w row
    obtain ⟨vs,t,rest,tail,size,ut⟩ := ih u
    exact ⟨v::vs,t,.next created rest,.next (ready.keep ut) tail,
      congrArg Nat.succ size,World.append wu ut⟩

end JsProof.Test262.TemporalLargeShift

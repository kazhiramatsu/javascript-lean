import FlowClassStringUnitSlot

/-! Compile one comparison, including the computed index key and the
    exact increment. Both array reads refer to the same table heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StringUnits.UnitFlow
open Values (Text Number)
open GeneratorMeta (V key)
open Objects (Heap ObjectId)
open Objects.Strings.Series (fromCode single addition Sum)
open Objects.Assign (indexKey)
open Flow.Linear (effect sequence machine insist fetch expectTrue Confirms)
open Flow.Linear.Query (Reads)
open AccessorCatalogue (realm callable)

def row (p : Table) (i : Nat) (x : Input) (y : Text) : Code Unit :=
  (expectTrue (test p i)).bind fun _ =>
  (expectTrue (decide ((indexKey i).arrayIndex = some i))).bind fun _ =>
  (slot 1 i (value x)).bind fun _ =>
  (left p.column.convert x).bind fun actual =>
  (slot 2 i (text y)).bind fun _ =>
  (expectTrue (decide (actual = y))).bind fun _ =>
  expectTrue (decide (i + 1 ≤ 65536))

structure Row (p : Table) (i : Nat) (x : Input) (y : Text) : Prop where
  active : test p i = true
  key : (indexKey i).arrayIndex = some i
  first : DenseRead p.heap 1 i (value x)
  agrees : Matched p.column.convert x y
  second : DenseRead p.heap 2 i (text y)
  small : i + 1 ≤ 65536

theorem Row.next {p i x y n} (ok : Row p i x y) (tail : Iterate p (i+1) n) : Iterate p i n :=
  .next ok.active ok.key ⟨x,y,ok.first,ok.agrees,ok.second⟩ (addition ok.small) tail

theorem row_iff {p i x y t} :
    Flow.Runs machine (row p i x y) p.heap () t ↔ Row p i x y ∧ t = p.heap := by
  rw [row,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,test,rest⟩
    obtain ⟨active,rfl⟩ := (Confirms.test _ _).run.mp test
    obtain ⟨_,_,parsed,rest⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨valid,rfl⟩ := (Confirms.test _ _).run.mp parsed
    obtain ⟨_,_,read,rest⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨first,rfl⟩ := slot_iff.mp read
    obtain ⟨v,_,got,rest⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨agrees,rfl⟩ := left_iff.mp got
    obtain ⟨_,_,read,rest⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨second,rfl⟩ := slot_iff.mp read
    obtain ⟨_,_,same,increment⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨eq,rfl⟩ := (Confirms.test _ _).run.mp same
    cases of_decide_eq_true eq
    obtain ⟨small,rfl⟩ := (Confirms.test _ _).run.mp increment
    exact ⟨⟨active,of_decide_eq_true valid,first,agrees,second,of_decide_eq_true small⟩,rfl⟩
  rintro ⟨ok,rfl⟩
  refine ⟨_,_,(Confirms.test _ _).run.mpr ⟨ok.active,rfl⟩,?_⟩
  apply Flow.Runs.bind ((Confirms.test _ _).run.mpr ⟨decide_eq_true ok.key,rfl⟩)
  apply Flow.Runs.bind (slot_iff.mpr ⟨ok.first,rfl⟩)
  apply Flow.Runs.bind (left_iff.mpr ⟨ok.agrees,rfl⟩)
  apply Flow.Runs.bind (slot_iff.mpr ⟨ok.second,rfl⟩)
  apply Flow.Runs.bind ((Confirms.test _ _).run.mpr ⟨decide_eq_true rfl,rfl⟩)
  exact (Confirms.test _ _).run.mpr ⟨decide_eq_true ok.small,rfl⟩

end JsProof.Test262.StringUnits.UnitFlow

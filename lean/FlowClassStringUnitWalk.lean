import FlowClassStringUnitRow

/-! A list cursor is evidence about positions in the original two arrays.
    The VM never advances by replacing them with smaller arrays. -/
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

def Cursor (p : Table) (i : Nat) (xs : List Input) (ys : List Text) : Prop :=
  i + xs.length = p.last + 1 ∧
  ∀ j, Objects.Arrays.slot ((p.xs.map value).map some) (i+j) =
          Objects.Arrays.slot ((xs.map value).map some) j ∧
        Objects.Arrays.slot ((p.ys.map text).map some) (i+j) =
          Objects.Arrays.slot ((ys.map text).map some) j

theorem start {p} (ok : Complete p) : Cursor p 0 p.xs p.ys := by
  refine ⟨(Nat.zero_add _).trans ok.length,fun j => ?_⟩
  rw [Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem advance {p i x y xs ys} (atHead : Cursor p i (x::xs) (y::ys)) :
    Cursor p (i+1) xs ys := by
  constructor
  · rw [Nat.succ_add]
    exact atHead.1
  intro j
  rw [Nat.succ_add]
  exact atHead.2 (j+1)

theorem current {p i x y xs ys} (ok : Complete p) (atHead : Cursor p i (x::xs) (y::ys))
    (hit : Matched p.column.convert x y) : Row p i x y := by
  have inside : i ≤ p.last := Nat.le_trans (Nat.le_add_right i xs.length)
    (Nat.le_of_eq (Nat.succ.inj atHead.1))
  obtain ⟨on,parsed,_⟩ := ok.active inside
  have valid : i < p.xs.length := by rw [ok.length]; exact Nat.succ_le_succ inside
  have bound : p.xs.length ≤ Objects.Arrays.maxLength := by
    rw [ok.length]; exact Nat.le_trans ok.bound (by decide)
  obtain ⟨l,r⟩ := atHead.2 0
  refine ⟨on,parsed,dense (xs := p.xs.map value) rfl ?_ ?_ l,hit,
    dense (xs := p.ys.map text) rfl ?_ ?_ r,Nat.le_trans (Nat.succ_le_succ inside) ok.bound⟩
  · rw [List.length_map]; exact bound
  · rw [List.length_map]; exact valid
  · rw [List.length_map,← ok.paired.length]; exact bound
  · rw [List.length_map,← ok.paired.length]; exact valid

def walk (p : Table) (i : Nat) : List Input → List Text → Code Nat
  | [],[] => (expectTrue (!test p i)).bind fun _ => .done i
  | x::xs,y::ys => (row p i x y).bind fun _ => walk p (i+1) xs ys
  | [],_::_ | _::_,[] => .blocked "unpaired columns"

theorem forward {p i xs ys} (ok : Complete p) (c : Cursor p i xs ys)
    (xsMatch : Matches p.column.convert xs ys) :
    Flow.Runs machine (walk p i xs ys) p.heap (p.last+1) p.heap := by
  induction xsMatch generalizing i with
  | done =>
    have eq : i = p.last + 1 := c.1
    rw [walk,eq,ok.exit]
    exact .bind ((Confirms.test _ _).run.mpr ⟨rfl,rfl⟩) .done
  | step matchHead _ ih =>
    rw [walk]
    exact .bind (row_iff.mpr ⟨current ok c matchHead,rfl⟩) (ih (advance c))

end JsProof.Test262.StringUnits.UnitFlow

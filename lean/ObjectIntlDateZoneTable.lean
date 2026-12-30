import ObjectIntlResultEnumerable
import ObjectIntlOptions

/-!
String-keyed entries of an ordinary object literal. Require pairwise distinct keys with non-index rank, exclude the special prototype setter, and retain each own value before and after the key array is created.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateZone
open Values (Text)
open ResultTable (Good result)
open Enumerate (spelling ordinary Enumerates Created)
abbrev Entry := Text × Text

def names (xs : List Entry) := xs.map Prod.fst
def fill : List Entry → Text → Value
  | [],_ => .undef
  | (k,v)::xs,name => if name = k then spelling v else fill xs name

def dictionary (xs : List Entry) := result (fill xs) (names xs)

def legal (xs : List Entry) :=
  ResultTable.allowed (names xs) && (names xs).all fun key => decide (key ≠ Options.ascii "__proto__")

theorem key {p : Entry} {xs} (member : p ∈ xs) : p.1 ∈ names xs := by
  induction member with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem lookup {xs} (unique : (names xs).Nodup) {p : Entry} (member : p ∈ xs) :
    fill xs p.1 = spelling p.2 := by
  induction xs with
  | nil => cases member
  | cons x xs ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp unique
    obtain ⟨k,v⟩ := x
    cases member with
    | head => rw [fill,ite_eq_left rfl]
    | tail _ hit =>
      have active := key hit
      have ne : p.1 ≠ k := by
        intro eq;rw [eq] at active;exact absent active
      rw [fill,ite_eq_right ne,ih rest hit]

structure Extracted (xs : List Entry) : Prop where
  namesOK : Good (names xs)
  standard : ∀ s ∈ names xs, s ≠ Options.ascii "__proto__"
  visits : ∀ {S} {h : Heap S} {i}, h.node i = some (dictionary xs) →
    ∀ factory call box,
    ∃ out j, Enumerates (ordinary factory call box) h (.enumerable .keys) (.object i) out ∧
      out.result = .normal j ∧ Created factory h ((names xs).map spelling) j out.heap ∧
      ∀ p ∈ xs, Get call out.heap i (.string p.1) (.object i) 2 (.normal (spelling p.2),out.heap)

theorem extracted {xs} (ok : legal xs = true) : Extracted xs := by
  rw [legal,Bool.and_eq_true,Values.checked_all] at ok
  have good := ResultTable.admitted ok.1
  refine ⟨good,fun s hit => of_decide_eq_true (ok.2 s hit),?_⟩
  intro S h i node f call box
  obtain ⟨out,j,run,done,made⟩ := good.visible node f call box
  refine ⟨out,j,run,done,made,?_⟩
  intro p mem
  have owned := ResultTable.own (key mem) (fill xs)
  rw [lookup good.unique mem] at owned
  exact ⟨some ⟨i,.fresh (spelling p.2)⟩,.own (made.preserves node) owned,.data⟩

end JsProof.Objects.Intl.DateZone

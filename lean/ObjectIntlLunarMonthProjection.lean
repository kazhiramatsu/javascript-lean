import ObjectIntlLunarFieldsSearch
import ObjectIntlDateFractionMap

/-!
Map the value slot of each actual record into a fresh dense array.
The scalar projection is an auxiliary witness for join only. It forgets
the source tags after mapping, keeping the original receiver and keys
in the proof of the property reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LunarMonth
open Values (Text)
open Options (ascii field)
open NumberSpan (Item refs textValue render)
open TemporalWall (heap)

open DateFraction (Fields pick inspect)
open ArrayJoin (item)

def erase (p : Item) : DatePlain.Entry := ⟨.literal,p.value⟩
def raw (ps : List Item) := ps.map erase

theorem rendered (ps) : DatePlain.render (raw ps) = render ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change p.value ++ DatePlain.render (raw ps) = p.value ++ render ps
    rw [ih]

theorem position {ps : List Item} {i p} (seen : item ps i = some p) :
    item (raw ps) i = some (erase p) := by
  induction ps generalizing i with
  | nil => cases seen
  | cons a xs ih => cases i with
    | zero => cases seen; rfl
    | succ _ => exact ih seen

theorem back {ps : List Item} {i e} (seen : item (raw ps) i = some e) :
    ∃ p, item ps i = some p ∧ e = erase p := by
  induction ps generalizing i with
  | nil => cases seen
  | cons a xs ih => cases i with
    | zero => cases seen; exact ⟨a,rfl,rfl⟩
    | succ _ => exact ih seen

def Access (ps : List Item) := ∀ i p, item ps i = some p →
  inspect (heap false ps) (1+i) (field "value") (pick (raw ps) (.object (1+i)))

theorem access {ps : List Item} (small : ps.length ≤ Arrays.maxLength) :
    Access ps := by
  intro i p seen
  have actual := (TemporalWall.bound seen small false).2
  rw [Nat.add_comm 1]
  rw [pick,position seen,Nat.add_comm]
  exact actual

structure Rebuilt (ps : List Item) (cb : Calls Unit) (fn : ObjectId)
    (t : Heap Unit) (o : Object) : Prop where
  reads : Access ps
  mapped : ArrayCallback.DenseMap.Mapped cb (heap false ps) t 0 fn (pick (raw ps)) none (refs 1 ps)
  created : t.node (heap false ps).nodes.length = some o
  fields : Fields o 0 (raw ps)
  joined : ArrayJoin.Executes (DateFraction.join o (heap false ps).nodes.length) t
    (.object (heap false ps).nodes.length) (textValue []) (.normal (render ps),t) ps.length

theorem rebuilt {ps : List Item} (small : ps.length ≤ Arrays.maxLength)
    (room : (render ps).length ≤ 9007199254740991) (cb fn) :
    ∃ t o, Rebuilt ps cb fn t o := by
  have bound : (refs 1 ps).length ≤ Arrays.maxLength := by rw [NumberSpan.count]; exact small
  have node : (heap false ps).node 0 = some (ArrayCallback.Dense.buffer none (refs 1 ps)) := rfl
  obtain ⟨t,mapped⟩ := ArrayCallback.DenseMap.execute cb fn (pick (raw ps)) node bound
  obtain ⟨o,got,_,_,size,_⟩ := mapped.shape
  have len : (raw ps).length = ps.length := List.length_map _
  rw [NumberSpan.count, ← len] at size
  have cells : Fields o 0 (raw ps) := by
    intro i e seen
    obtain ⟨p,hit,rfl⟩ := back seen
    have loc := NumberSpan.lookup hit 1
    rw [Nat.add_comm 1 i] at loc
    have cell := mapped.output i _ (DateFraction.mappedSlot (pick (raw ps)) loc)
    rw [ArrayCallback.DenseMap.field,got,pick,seen] at cell
    exact cell
  refine ⟨t,o,access small,mapped,got,cells,?_⟩
  have result := DateFraction.assembled (r:=(heap false ps).nodes.length) (h:=t) size cells
    (by rw [rendered];exact room)
  rw [rendered,len] at result
  exact result

end JsProof.Objects.Intl.LunarMonth

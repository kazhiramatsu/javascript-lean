import ObjectIntlInfoRecords

/-!
ECMA-402 §15.5.17, Table 27: the weekend is a nonempty
ascending list, possibly noncontiguous. Show that default lexical
sorting of its one-digit numeric strings is observationally inert.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Info
open Values (Text)
open ArraySort (lex Entry Stable)
open ArrayCallback (indexValue)

def decimal (d : Day) : Text := [d.ordinal + 48]

theorem range (d : Day) : 1 ≤ d.ordinal ∧ d.ordinal ≤ 7 := by
  cases d <;> decide

structure Table27 (w : Week) : Prop where
  nonempty : w.weekend ≠ []
  order : w.weekend.Pairwise fun a b => a.ordinal ≤ b.ordinal

theorem ascending {xs : List Day}
    (h : xs.Pairwise (fun a b => a.ordinal ≤ b.ordinal)) :
    Alphabetical (xs.map decimal) := by
  induction xs with
  | nil => exact .nil
  | cons d ds ih =>
    obtain ⟨head,more⟩ := List.pairwise_cons.mp h
    refine .cons ?_ (ih more)
    intro y hit
    clear ih more h
    induction ds with
    | nil => cases hit
    | cons x ds ih =>
      rw [List.map_cons,List.mem_cons] at hit
      rcases hit with rfl|hit
      · have le := Nat.add_le_add_right (head x (.head _)) 48
        rw [decimal,decimal,lex]
        split
        · rfl
        next ne => exact decide_eq_true (Nat.lt_of_le_of_ne le ne)
      · exact ih (fun a mem => head a (.tail _ mem)) hit

def numerical : Nat → List Day → List Entry
  | _,[] => []
  | i,d::ds => ⟨.text (decimal d),i,indexValue d.ordinal⟩ :: numerical (i+1) ds

theorem earlier {ds : List Day} {i : Nat} {e : Entry} (hit : e ∈ numerical i ds) :
    i ≤ e.index ∧ ∃ t ∈ ds.map decimal, e.key = .text t := by
  induction ds generalizing i with
  | nil => cases hit
  | cons d ds ih =>
    rw [numerical,List.mem_cons] at hit
    rcases hit with rfl|hit
    · exact ⟨Nat.le_refl _,_,.head _,rfl⟩
    · obtain ⟨lo,t,mem,key⟩ := ih hit
      exact ⟨Nat.le_of_succ_le lo,t,.tail _ mem,key⟩

theorem identity (i : Nat) {ds : List Day} (ok : Alphabetical (ds.map decimal)) :
    Stable (numerical i ds) (numerical i ds) := by
  refine ⟨.refl _,?_⟩
  induction ds generalizing i with
  | nil => exact .nil
  | cons d ds ih =>
    rw [List.map_cons] at ok
    obtain ⟨head,more⟩ := List.pairwise_cons.mp ok
    rw [numerical]
    refine .cons ?_ (ih _ more)
    intro e hit
    obtain ⟨lt,w,mem,key⟩ := earlier hit
    refine ⟨?_,fun _ => lt⟩
    rw [key]
    exact head w mem

theorem sorted_days {w : Week} (ok : Table27 w) {ys}
    (stable : Stable (numerical 0 w.weekend) ys) :
    ys.map Entry.value = dayList w := by
  have project (ds : List Day) (i : Nat) :
      (numerical i ds).map Entry.value = ds.map fun d => indexValue d.ordinal := by
    induction ds generalizing i with
    | nil => rfl
    | cons x rest ih => rw [numerical,List.map_cons,List.map_cons,ih]
  rw [stable.unique (identity 0 (ascending ok.order)),project]
  rfl

end JsProof.Objects.Intl.Info

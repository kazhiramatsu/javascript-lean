import ObjectIntlOptions
import ObjectIntlEntryPairs
import ObjectIntlResultEnumerable

/-!
Object.entries snapshots the string keys and then reads the data values.
Use a separate object for each expected pair. BindPair supplies two live
pulls and IteratorClose for every destructuring callback parameter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ZoneClock
open Values (Text)
open Options (ascii field)
open Enumerate (spelling)
open ResultTable (result)

inductive Check where
  | same (name : Text)
  | parts (index : ObjectId) (hour minute : Text)
  deriving Repr, Lean.ToExpr

def Check.value : Check → Value
  | .same s => spelling s
  | .parts i _ _ => .object i

def pair (hour minute : Text) : Object :=
  {prototype:=some 0, properties:=[(field "hour",.fresh (spelling hour)),
    (field "minute",.fresh (spelling minute))]}

def Check.record : Check → Object
  | .same _ => {}
  | .parts _ h m => pair h m

structure Row where
  zone : Text
  check : Check
  deriving Repr, Lean.ToExpr

def Row.field (r : Row) := (r.zone,r.check.value)

def lookup (s : Text) : List Row → Value
  | [] => .undef
  | r::rs => if r.zone = s then r.check.value else lookup s rs

def keys (rs : List Row) := rs.map Row.zone
def data (rs : List Row) := result (fun k => lookup k rs) (keys rs)
def heap (rs : List Row) : Heap Unit :=
  ⟨{}::BindPair.parent::BindPair.proto::data rs::rs.map (fun r => r.check.record),()⟩

def backed (rs : List Row) : Check → Bool
  | .same _ => true
  | .parts i h m => decide ((heap rs).node i = some (pair h m))

def legal (rs : List Row) :=
  ResultTable.allowed (keys rs) &&
    rs.all fun r => decide (r.zone ≠ ascii "__proto__") && backed rs r.check

theorem member {rs : List Row} {r} (hit : r ∈ rs) : r.zone ∈ keys rs := by
  induction hit with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem found {rs : List Row} (one : (keys rs).Nodup) {r} (hit : r ∈ rs) :
    lookup r.zone rs = r.check.value := by
  induction rs with
  | nil => cases hit
  | cons x rs ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp one
    cases hit with
    | head => rw [lookup,ite_eq_left rfl]
    | tail _ tail =>
      have ne : x.zone ≠ r.zone := fun eq => no (eq.symm ▸ member tail)
      rw [lookup,ite_eq_right ne,ih rest tail]

theorem origin {rs} (yes : legal rs = true) : EntryPairs.Origin (heap rs) 3 (rs.map Row.field) := by
  rw [legal,Bool.and_eq_true] at yes
  have good := ResultTable.admitted yes.1
  refine ⟨⟨rfl,rfl,rfl⟩,?_,data rs,rfl,?_,?_⟩
  · have small := good.fits
    rw [keys,List.length_map] at small
    rw [List.length_map]
    exact small
  · rw [data,good.keys,keys,Enumerate.namesOf,List.map_map,List.map_map]
    rfl
  intro x hit
  have fromRow {ys : List Row} (inside : x ∈ ys.map Row.field) :
      ∃ y ∈ ys, x = y.field := by
    induction ys with
    | nil => cases inside
    | cons y ys ih =>
      cases inside with
      | head => exact ⟨y,.head _,rfl⟩
      | tail _ step =>
        obtain ⟨s,tail,eq⟩ := ih step
        exact ⟨s,.tail _ tail,eq⟩
  obtain ⟨r,mem,rfl⟩ := fromRow hit
  have access := ResultTable.own (member mem) (fun k => lookup k rs)
  rw [found good.unique mem] at access
  exact access

def Read (h : Heap Unit) : Check → Prop
  | .same _ => True
  | .parts i x y =>
    ∀ call, Get call h i (field "hour") (.object i) 2 (.normal (spelling x),h) ∧
      Get call h i (field "minute") (.object i) 2 (.normal (spelling y),h)

def Traversed (rs : List Row) :=
  ∃ h j ids, EntryPairs.Visit (heap rs) h 3 (rs.map Row.field) j ids ∧
    ∀ r ∈ rs, r.zone ≠ ascii "__proto__" ∧ Read h r.check

theorem traversed {rs} (ok : legal rs = true) : Traversed rs := by
  obtain ⟨h,j,ids,hits⟩ := EntryPairs.visited (origin ok)
  refine ⟨h,j,ids,hits,?_⟩
  rw [legal,Bool.and_eq_true,Values.checked_all] at ok
  intro r mem
  obtain ⟨away,node⟩ := Bool.and_eq_true_iff.mp (ok.2 r mem)
  refine ⟨of_decide_eq_true away,?_⟩
  cases b : r.check with
  | same _ => exact True.intro
  | parts i x y =>
    rw [b,backed] at node
    have atSlot := hits.kept (of_decide_eq_true node)
    exact fun _ => ⟨⟨some ⟨i,.fresh (spelling x)⟩,.own atSlot rfl,.data⟩,
      ⟨some ⟨i,.fresh (spelling y)⟩,.own atSlot rfl,.data⟩⟩

end JsProof.Objects.Intl.ZoneClock

import Test262IteratorResizeSyntax
import Test262TypedGetterObserve
import ObjectResizableView

/-! One nonshared, resizable, initially zeroed store shared by
distinct named typed-array views. All offsets and buffer sizes in
the source are scaled by the chosen element width. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.TypedViewPlan
open Values Objects
open IteratorResize (Region Site Buffer Image extent)
open TypedArrays (Element Witness)
open TypedGetter (Width Exact width exact_width)
open Resizable (Block Initialized)
open DataViews (pack pack_zero zeros)

abbrev Slot := IteratorResize.Name
abbrev Layout := List Site

def first (e : Element) : Block := extent e 4 zeros

def zero : Buffer := ⟨4,fun _ => 0⟩

theorem empty_image (e : Element) (le : Bool) : Image e le zero (first e) := by
  refine ⟨by decide,rfl,rfl,?_⟩
  intro i _
  change (TypedArrayResize.format e).decode (pack (zeros 0) le (i*e.bytes) e.bytes) = _
  rw [pack_zero (bytes:=zeros) (buffer:=0) (fun _ => rfl)]
  exact ForOf.Resize.zero e

def witness (x : Slot) (r : Region) (e : Element) (b : Block) : Witness :=
  Resizable.sample x.index (r.view e) b

def locate : Layout → Slot → Option Region
  | [],_ => none
  | site :: xs,x => if x = site.name then some site.region else locate xs x

def valid : Layout → Bool
  | [] => true
  | site :: xs =>
    decide (site.region.endPos ≤ 4) && (locate xs site.name).isNone && valid xs

structure Opened (layout : Layout) (e : Element) (le : Bool) : Prop where
  unit : Width e
  initial : Exact (4*e.bytes)
  capacity : Exact (8*e.bytes)
  blank : Image e le zero (first e)
  unique : valid layout = true
  created : ∀ {x r}, locate layout x = some r →
    Exact (r.offset*e.bytes) ∧ (∀ n, r.count = some n → Exact n) ∧
    Initialized x.index (r.view e) (first e) (witness x r e (first e))

variable {layout : Layout} {x : Slot} {r : Region}

theorem fits {n : Nat} (ok : valid layout = true)
    (found : locate layout x = some r) (space : 4 ≤ n) : r.endPos ≤ n := by
  induction layout with
  | nil => cases found
  | cons site rest ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    rw [locate] at found
    split at found
    · cases found; exact Nat.le_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp head).1) space
    · exact ih tail found

theorem opened (ok : valid layout = true) (e : Element) (le : Bool) : Opened layout e le := by
  refine ⟨width _,exact_width (by unfold TypedGetter.Small;decide) _,exact_width (by unfold TypedGetter.Small;decide) _,
    empty_image e le,ok,?_⟩
  intro x r found
  have room := fits ok found (Nat.le_refl _)
  have offset := Nat.le_trans (Nat.le_add_right _ _) room
  obtain ⟨aligned,bound⟩ := IteratorResize.construct room e
  refine ⟨exact_width (Nat.le_trans offset (by decide)) _,?_,aligned,bound,rfl⟩
  intro n len
  unfold Region.endPos at room
  rw [len] at room
  exact DataViews.index_natural
    (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) room) (by decide))

theorem resize_width {n} (ok : n ≤ 8) (e : Element) : Exact (n*e.bytes) :=
  exact_width (Nat.le_trans ok (by decide)) e

end JsProof.Test262.TypedViewPlan

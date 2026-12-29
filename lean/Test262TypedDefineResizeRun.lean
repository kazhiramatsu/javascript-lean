import Test262TypedDefineResizeKey
import Test262TypedViewObserve

/-! Preparation, effects of the property-key conversion and the
descriptor application are separate transitions over the same store.
The expected array is only inspected after the indexed write. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.TypedDefineResize
open Values Objects TypedViewPlan TypedViewWrite
open IteratorResize (Buffer Image Site)
open TypedArrays (Element)
open TypedViewDefine (Applied)
open Resizable (Block Resize)

inductive Goal where
  | raises (typeError : Bool)
  | returns (expected : List Nat)
  deriving Repr, Lean.ToExpr

structure Case where
  site : Site
  prior : Option Nat
  during : Nat
  index : Nat
  value : Nat
  goal : Goal
  deriving Repr, Lean.ToExpr

abbrev Program := List Case

def before : Option Nat → Buffer
  | none => zero
  | some n => zero.after n

def Case.current (p : Case) := (before p.prior).after p.during

def result (p : Case) : Goal → Bool
  | .raises expected => decide (¬ p.index < count p.site.region p.current) && expected
  | .returns values =>
    decide (p.index < count p.site.region p.current) &&
      TypedViewObserve.check p.site.region
        (IteratorStable.setCell p.current (p.site.region.offset+p.index) p.value) values

def checked (p : Case) : Bool :=
  valid [p.site] && decide (p.prior.getD 0 ≤ 8) && decide (p.during ≤ 8) &&
    decide (p.index < 10) && decide (p.value < 21) && result p p.goal

def check (p : Program) := p.all checked

inductive Prepared (e : Element) : Option Nat → Block → Prop where
  | unchanged : Prepared e none (first e)
  | moved : TypedGetter.Exact (n*e.bytes) →
      Resize 0 (first e) (n*e.bytes) true (true,b) → Prepared e (some n) b

inductive Completed (p : Case) (e : Element) (le : Bool) (b : Block) : Goal → Prop where
  | denied :
      Applied p.site.name p.site.region e le b p.index p.value false b →
      Completed p e le b (.raises true)
  | written :
      Applied p.site.name p.site.region e le b p.index p.value true c →
      (p.site.region.offset+p.index+1)*e.bytes ≤ b.size →
      TypedViewObserve.Observed (sample p.site.name p.site.region e le c) values →
      Completed p e le b (.returns values)

def Ran (p : Case) (e : Element) (le : Bool) : Prop :=
  Opened [p.site] e le ∧ ∃ b c, Prepared e p.prior b ∧ Image e le (before p.prior) b ∧
    TypedGetter.Exact (p.during*e.bytes) ∧
    Resize 0 b (p.during*e.bytes) true (true,c) ∧
    TypedViewKey.toKey (p.during*e.bytes) p.index b =
      some (.normal (Assign.indexKey p.index),TypedViewKey.realm c) ∧
    Image e le p.current c ∧ Completed p e le c p.goal

def Verified (p : Program) : Prop :=
  ∀ c ∈ p, ∀ e le, Ran c e le

theorem prepared {n : Option Nat} (e : Element) (le : Bool) (ok : n.getD 0 ≤ 8) :
    ∃ b, Prepared e n b ∧ Image e le (before n) b := by
  cases n with
  | none => exact ⟨_,.unchanged,empty_image _ _⟩
  | some n =>
    obtain ⟨c,step,after⟩ := (empty_image e le).change (n:=n) ok
    exact ⟨c,.moved (resize_width ok _) step,after⟩

theorem completed {p : Case} {e le c g} (image : Image e le p.current c)
    (small : p.index < 10) (bound : p.value < 21)
    (ok : result p g = true) : Completed p e le c g := by
  cases g with
  | raises expected =>
    obtain ⟨no,rfl⟩ := Bool.and_eq_true_iff.mp ok
    exact .denied (TypedViewDefine.refused _ image small (of_decide_eq_true no) _)
  | returns values =>
    obtain ⟨live,compare⟩ := Bool.and_eq_true_iff.mp ok
    have live : p.index < count p.site.region p.current := of_decide_eq_true live
    obtain ⟨_,applied,after,within⟩ := TypedViewDefine.defined p.site.name image small live bound
    exact .written applied within (TypedViewObserve.observed _ after compare)

theorem ran {p : Case} (ok : checked p = true) (e : Element) (le : Bool) : Ran p e le := by
  obtain ⟨pre,out⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pre,value⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨pre,index⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨pre,growth⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨shape,prior⟩ := Bool.and_eq_true_iff.mp pre
  have available : p.during ≤ 8 := of_decide_eq_true growth
  have key : p.index < 10 := of_decide_eq_true index
  obtain ⟨b,start,image⟩ := prepared (n:=p.prior) e le (of_decide_eq_true prior)
  obtain ⟨c,step,after⟩ := image.change available
  exact ⟨opened shape e le,b,c,start,image,resize_width available _,step,
    TypedViewKey.ordered step key,after,completed after key (of_decide_eq_true value) out⟩

theorem verified {p} (ok : check p = true) : Verified p := fun _ member =>
  ran ((checked_all checked p).mp ok _ member)

end JsProof.Test262.TypedDefineResize

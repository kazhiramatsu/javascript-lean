import Test262TypedRABBoundReject

/-!
The same block is passed to every attempted constructor. The exact
arithmetic decision depends on the width only. A four-width check
therefore covers each of the optional Float16 and derived entries
without assuming a sample constructor or an implicit view length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABBound
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrays.Region (Input Constructed Fault)
open TypedArrayStates (targetId bufferId)
open TypedCtorBuffer (Argument Call State Backing)
open TypedCtorBuffer (start)
open DataViews (toIndex)
open TypedArrayFamily (holderNode own_key Visits visits_iff)
open TypedArrayBrands (number)

def projected (e : Element) : Heap Unit :=
  ⟨[holderNode e .constructor (.named "BYTES_PER_ELEMENT"),{prototype:=some 0}],()⟩

def Inherited (e : Element) := ∀ f : Calls Unit,
  Get f (projected e) 1 (key "BYTES_PER_ELEMENT") (.object 1) 2
    (.normal (number e.bytes),projected e)

theorem inherited (e : Element) : Inherited e := by
  intro f
  refine ⟨_,.parent (o:={prototype:=some 0}) rfl rfl rfl (.own
    (o:=holderNode e .constructor (.named "BYTES_PER_ELEMENT")) rfl ?_),
    .data (w:=false) (e:=false) (c:=false)⟩
  exact own_key _ _ _

def Program.calls (p : Program) (w : Nat) :=
  p.all ++ (if p.wider < w then p.extra else [])

def Program.check (p : Program) (w : Nat) :=
  (p.calls w).all fun q => q.rejects w p.size

abbrev Safe (p : Program) :=
  p.size ≤ p.maximum ∧ p.maximum ≤ ArraySearch.limit ∧
  p.wider ≤ ArraySearch.limit ∧ p.all ≠ [] ∧ p.extra ≠ []

def verify (p : Program) :=
  decide (p.size ≤ p.maximum ∧ p.maximum ≤ ArraySearch.limit ∧
    p.wider ≤ ArraySearch.limit) && !p.all.isEmpty && !p.extra.isEmpty &&
  p.check 1 && p.check 2 && p.check 4 && p.check 8

structure Run (p : Program) (e : Element) : Prop where
  width : TypedGetter.Width e
  derived : Inherited e
  exactWidth : Exact e.bytes
  first : start e (backing p.size) false = live p.size
  checks : ∀ q ∈ p.calls e.bytes, q.Applies e p.size

structure Passed (p : Program) : Prop where
  init : Exact p.size
  capacity : Exact p.maximum
  test : Exact p.wider
  shape : Safe p
  loops : ∀ enabled, Visits (Run p) (ForOf.Resize.constructors enabled)

theorem verified {p : Program} (yes : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨⟨⟨⟨⟨⟨bound,max,comparison⟩,calls⟩,extras⟩,one⟩,two⟩,four⟩,eight⟩ := yes
  refine ⟨exact (Nat.le_trans bound max),exact max,exact comparison,
    ⟨bound,max,comparison,?_,?_⟩,?_⟩
  · intro bad
    rw [bad] at calls
    cases calls
  · intro bad
    rw [bad] at extras
    cases extras
  · intro enabled
    apply visits_iff.mpr
    intro e _
    have ok : p.check e.bytes = true := by cases e <;> assumption
    rw [Program.check,Values.checked_all] at ok
    exact ⟨TypedGetter.width _,inherited _,width _,rfl,
      fun q member => Attempt.rejected (ok q member)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedRABBound

import ObjectIntlResultEnumerable
import ObjectEnumerateRows
import ObjectArrayLiteralIterator

/-!
ECMA-262 (2025) §§7.3.24 and 20.1.2.5.
Object.entries of an ordinary, finite dictionary. Each own-key read
and pair allocation is observable in the same heap. Each fresh pair
and outer array also admits ordinary dense traversal. Prototypes for
these arrays are erased only where all indexed reads hit own properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ResultTable
open Values (Text)
open Enumerate (Fields Rows create created create_small item)
open ArrayJoin.Dense (array)

def fields (fill : Payload) (ks : Names) : Fields :=
  ks.map fun k => (k,fill k)

variable {S : Type} {ks : Names}

def factory : Arrays.Factory S := ⟨none,fun _ s => s⟩

def Readable (h : Heap S) (i : ObjectId) (vs : List Value) :=
  ∃ z, Iteration.Indexed.Collected (Iteration.Indexed.plain ⟨0,1⟩)
    (Iteration.Indexed.start h i .value) vs z ∧ z.heap.node i = some (array id vs) ∧
    z.cursor.source = none

inductive Pairs (h : Heap S) : Fields → List Value → Prop where
  | nil : Pairs h [] []
  | more : Readable h a (item k x) → Pairs h xs vs → Pairs h ((k,x)::xs) (.object a::vs)

variable {i j : ObjectId} {h t : Heap S} {xs : Fields} {vs : List Value}

theorem allocated (size : vs.length ≤ Arrays.maxLength) (made : create factory h vs = some (i,t)) :
    t.node i = some (array id vs) := by
  obtain ⟨o,alive,built⟩ := (Enumerate.created made).shape
  rw [Arrays.literal,List.length_map,ite_eq_left size] at built
  cases built
  exact alive

theorem identify (i : ObjectId) (xs : Fields) (h : Heap S) :
    ∃ vs t e, Rows factory i h xs vs t e := by
  induction xs generalizing h with
  | nil => exact ⟨_,_,_,.done⟩
  | cons x xs ih =>
    obtain ⟨a,k,hk⟩ := create_small (vs:=item x.1 x.2) factory h (by change 2 ≤ Arrays.maxLength; decide)
    obtain ⟨_,_,_,rows⟩ := ih k
    exact ⟨_,_,_,.next hk rows⟩

theorem pairs {e} (made : Rows factory i h xs vs t e) {z : Heap S}
    (keep : ∀ {j o}, t.node j = some o → z.node j = some o) :
    Pairs z xs vs := by
  induction made with
  | done => exact .nil
  | next hit rest ih =>
    have pair := allocated (by change 2 ≤ Arrays.maxLength; decide) hit
    exact .more (Iteration.Indexed.Literal.dense _ (keep (rest.kept pair)) (by change 2 ≤ Arrays.maxLength; decide)) (ih keep)

theorem source (fill : Payload) (ks : Names) :
    Enumerate.Visible (result fill ks) (fields fill ks) := by
  intro x hx
  have identifyKey {ys : Names} (mem : x ∈ fields fill ys) :
      x.1 ∈ ys ∧ x.2 = fill x.1 := by
    induction ys with
    | nil => cases mem
    | cons k ys ih =>
      cases mem with
      | head => exact ⟨.head _,rfl⟩
      | tail _ rest => exact ⟨.tail _ (ih rest).1,(ih rest).2⟩
  obtain ⟨mem,eq⟩ := identifyKey hx
  rw [eq]
  exact own mem fill

structure Entries (i : ObjectId) (h t : Heap S) (xs : Fields) : Prop where
  steps : ∃ j vs e, (∀ call, Enumerate.Enumerates
      (Enumerate.ordinary factory call Assign.noBox) h (.enumerable .entries) (.object i)
      ⟨.normal j,t,e⟩) ∧ Readable t j vs ∧ Pairs t xs vs
  keeps : ∀ {a o}, h.node a = some o → t.node a = some o

theorem Good.entries (good : Good ks) {fill : Payload}
    (node : h.node i = some (result fill ks)) :
    ∃ t, Entries i h t (fields fill ks) := by
  obtain ⟨vs,k,e,rows⟩ := identify i (fields fill ks) h
  have small : vs.length ≤ Arrays.maxLength := by
    rw [rows.length,fields,List.length_map]
    exact good.fits
  obtain ⟨j,t,end_⟩ := create_small factory k small
  have keys : (result fill ks).ownKeys = Enumerate.namesOf (fields fill ks) := by
    rw [good.keys,Enumerate.namesOf,fields,List.map_map]
    rfl
  exact ⟨t,⟨j,vs,_,fun c => rows.enumerated c node keys (source fill ks) end_,
    Iteration.Indexed.Literal.dense _ (allocated small end_) small,
    pairs rows (Enumerate.created end_).preserves⟩,fun v => (Enumerate.created end_).preserves (rows.kept v)⟩

end JsProof.Objects.Intl.ResultTable

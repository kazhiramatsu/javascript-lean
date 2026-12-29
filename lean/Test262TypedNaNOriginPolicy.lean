import Test262TypedNaNCopySlice

/-!
ECMA-262 (2025) §25.1.3.17. For fixed element type and endianness
let each position in the unmodified NaNs array choose its own payload.
This generalizes one global canonical choice. The origin belongs to the
input array, not to a buffer address or to the Number after readback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedNaNOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Factory Features Visits floats)
open TypedArraySetup (factories tracks)
open TypedArrayIndex (Snapshot)
open DataViews (History Encoding Admits replay Bytes)
open ByteConversions (Column atIndex)
open TypedColumn (Normalized Writes Built)
open TypedArrayStates (firstId secondId bufferId)
open TypedStaticStore (record layout)
open TypedNaNCopy (Float Inputs nan count column stock source loaded batch Cases visits
  front back Equal whole)
open TypedSpecies (outputBuffer resultId sourceBuffer)
open TypedSpeciesDefault (fresh)
open DataViews (Update)
open TypedColumn (update)
open TypedArrayResize (format)

abbrev Choice := Nat → Option Nat

def pick (choose : Choice) (w : Update) :=
  match choose (w.span.start / w.span.width) with
  | some q => if w.variableNaN then q else w.word
  | none => w.word

theorem origin {w : Witness} (base : w.view.offset = 0) (le : Bool)
    (i bits : Nat) (choose : Choice) :
    pick choose (update w le i bits true) = (choose i).getD bits := by
  change (match choose ((w.view.offset+i*w.view.element.bytes)/w.view.element.bytes) with
    | some q => if true = true then q else bits
    | none => bits) = _
  rw [base,Nat.zero_add,Nat.mul_div_cancel _ w.view.element.positive]
  cases choose i <;> rfl

inductive Paired (a b : Witness) (le : Bool) : History → History → Prop where
  | empty : Paired a b le [] []
  | more : Paired a b le l r → Paired a b le (update a le i word varied::l)
      (update b le i word varied::r)

variable {a b : Witness} {le : Bool} {i : Nat} {xs ys : Column} {l r t : History}

theorem counterpart (kind : a.view.element = b.view.element)
    (writes : Writes a le i xs ys l t) (before : Paired a b le l r) :
    ∃ u, Writes b le i xs ys r u ∧ Paired a b le t u := by
  induction writes generalizing r with
  | nil => exact ⟨_,.nil,before⟩
  | @cons x d n flag y i xs ys start last converter encoded decoded _ ih =>
    rw [kind] at converter encoded decoded
    obtain ⟨u,other,paired⟩ :=
      ih (Paired.more (i:=i) (word:=n) (varied:=flag) before)
    exact ⟨u,.cons converter encoded decoded other,paired⟩

theorem Paired.bytes (pair : Paired a b le l r)
    (kind : a.view.element = b.view.element) (pos : a.view.offset = b.view.offset)
    (choose : Choice) (j : Nat) :
    replay (pick choose) l a.view.buffer j = replay (pick choose) r b.view.buffer j := by
  induction pair with
  | empty => rfl
  | @more l r i word flag _ ih =>
    obtain ⟨_,⟨e,_,off,_⟩,_⟩ := a
    obtain ⟨_,⟨d,_,atB,_⟩,_⟩ := b
    change e = d at kind
    change off = atB at pos
    subst d atB
    simp only [replay,DataViews.Span.write,update,TypedArrayIndex.region,Snapshot.span,ih,true_and]
    rfl

theorem Paired.allowed (pair : Paired a b le l r)
    (kind : a.view.element = b.view.element) (pos : a.view.offset = b.view.offset)
    (choose : Choice) (permitted : Admits (pick choose) l) : Admits (pick choose) r := by
  induction pair with
  | empty => exact permitted
  | @more l r i word flag _ ih =>
    intro w hit
    cases hit with
    | tail _ rest => exact ih permitted.tail _ rest
    | head =>
      have one := permitted _ (.head _)
      obtain ⟨_,⟨e,_,off,_⟩,_⟩ := a
      obtain ⟨_,⟨d,_,atB,_⟩,_⟩ := b
      change e = d at kind
      change off = atB at pos
      subst d atB
      exact one

def combined (choose : Choice) (l r : History) : Bytes :=
  fun b i => if b = outputBuffer then replay (pick choose) r outputBuffer i
    else loaded (replay (pick choose) l) b i

theorem compared {e : Element} (pair : Paired (stock e) (fresh e count) le l r)
    (choose : Choice) :
    Equal (front sourceBuffer (count*e.bytes)) (back outputBuffer (count*e.bytes))
      (count*e.bytes) (combined choose l r) :=
  whole (fun i _ => pair.bytes rfl rfl choose i)
end JsProof.Test262.TypedNaNOrigin

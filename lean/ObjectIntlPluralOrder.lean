import ObjectIntlResultFilter
import ObjectIntlPluralOrderInput

/-!
Restrict the ECMA-402 resolved-options tables to a known upper bound.
Prior PluralRules editions have neither notation slot. With the newer
editions the three inputs select standard notation, so compactDisplay is
still absent. The NumberFormat branch has both digit pairs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.PluralOrder
open ResultTable
open Options (ascii)
open Values (Text)
open Digits.Access (peek)

def service (number : Bool) := if number then Service.number else Service.plural

def layout (number : Bool) := if number then Form.currency.layout else Form.significant.layout

def upper (number : Bool) : Names :=
  if number then layout true else (layout false).filter fun k => decide (k ≠ ascii "compactDisplay")

def Cell.present (c : Cell) (modern : Bool) (k : Text) : Bool :=
  if k = ascii "currency" ∨ k = ascii "currencyDisplay" ∨ k = ascii "currencySign" then
    decide (peek c.merged "style" = text "currency")
  else if k = ascii "unit" ∨ k = ascii "unitDisplay" then
    decide (peek c.merged "style" = text "unit")
  else if k = ascii "compactDisplay" then decide (peek c.merged "notation" = text "compact")
  else if k = ascii "notation" then c.number || modern
  else if k = ascii "minimumFractionDigits" ∨ k = ascii "maximumFractionDigits" then
    c.parts.fraction.isSome
  else if k = ascii "minimumSignificantDigits" ∨ k = ascii "maximumSignificantDigits" then
    c.parts.significant.isSome
  else true

def Cell.keys (c : Cell) (modern : Bool) :=
  (layout c.number).filter (c.present modern)

theorem dropping {p q : Text → Bool} (contained : ∀ k, p k = true → q k = true) (ks : Names) :
    (ks.filter q).filter p = ks.filter p := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    cases draw : q k with
    | true => rw [List.filter_cons_of_pos draw,List.filter_cons,List.filter_cons (xs:=ks),ih]
    | false =>
      have notKept : p k ≠ true := fun e => by cases draw.symm.trans (contained k e)
      rw [List.filter_cons_of_neg (by rw [draw];decide),List.filter_cons_of_neg notKept,ih]

theorem displayed (c : Cell) (modern : Bool) :
    c.keys modern = (upper c.number).filter (c.present modern) := by
  rw [Cell.keys,upper]
  cases isNumber : c.number with
  | true => rfl
  | false =>
    apply Eq.symm
    apply dropping
    intro k mem
    refine decide_eq_true ?_
    intro bad
    cases bad
    have no : c.present modern (ascii "compactDisplay") = false := by
      cases c <;> try cases isNumber
      all_goals cases modern <;> kernel_rfl
    cases no.symm.trans mem

def materialize (c : Cell) (modern : Bool) (fill : Payload)
    (_i : ObjectId) (_args : List Value) (h : Heap Unit) : Option (Outcome Unit ObjectId) :=
  let (j,t) := h.allocate (result fill (c.keys modern))
  some (.normal j,t)

structure Observed (c : Cell) (modern : Bool) (fill : Payload) (h : Heap Unit)
    (self : ObjectId) (expected : Names) (j : ObjectId) (t : Heap Unit) : Prop where
  ok : ∀ old ops enabled,
    method (service c.number) ops enabled (register old self (service c.number))
      (.object self) h (materialize c modern fill) = some (.normal j,t)
  fresh : h.node j = none
  matchKeys : Compared t j fill expected (c.keys modern)
  arrays : ∀ f : Arrays.Factory Unit, ∃ i h' k t',
      Enumerate.Created f t ((c.keys modern).map Enumerate.spelling) i h' ∧
      Enumerate.Created f h' ((c.keys modern).map Enumerate.spelling) k t' ∧ i ≠ k

theorem observed {c : Cell} {ks : Names} (valid : Good ks) (bound : ks = upper c.number)
    {h : Heap Unit} {parent : Object} (proto : h.node 0 = some parent)
    (root : parent.prototype = none)
    (clean : ∀ k ∈ ks, parent.own (.string k) = none)
    (modern : Bool) (fill : Payload) (self : ObjectId) :
    ∃ j t, Observed c modern fill h self ks j t := by
  let target := result fill (c.keys modern)
  let dest := h.allocate target
  have compared : Compared dest.2 dest.1 fill ks (c.keys modern) := by
    have installed : dest.2.node dest.1 = some (result fill (c.keys modern)) := h.node_allocate _
    rw [displayed,← bound] at installed ⊢
    exact compare valid installed (Heap.allocate_preserves proto _) root clean
  refine ⟨dest.1,dest.2,?_,h.allocate_fresh target,compared,?_⟩
  · intro old ops enabled
    rw [accepted (initialized_here old self (service c.number))]
    rfl
  · intro f
    have small : ((c.keys modern).map Enumerate.spelling).length ≤ Arrays.maxLength := by
      rw [List.length_map]; exact compared.fits
    obtain ⟨i,h',created⟩ := Enumerate.create_small f dest.2 small
    obtain ⟨k,t',other⟩ := Enumerate.create_small f h' small
    have a := Enumerate.created created
    have b := Enumerate.created other
    refine ⟨i,h',k,t',a,b,?_⟩
    intro eq
    cases eq
    have bad := b.fresh
    obtain ⟨_,node,_⟩ := a.shape
    rw [node] at bad
    cases bad

end JsProof.Objects.Intl.PluralOrder

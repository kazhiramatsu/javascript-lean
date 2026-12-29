import Test262ArgumentProbeSlots
import ObjectStringSeriesUnits
import Test262ObjectBoxValues
import Test262AnnexPropertyHeap

/-!
ECMA-262 16th edition §§10.4.4.6–7, 13.2.4 and 13.3.8.1. An array expression allocates one argument even when it consists entirely of holes. The function has no formal parameters, so no mapped index is observable. Arguments length and own indexed reads retain the heap independently of any inherited getter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ListActuals
open Values (Text Number)
open GeneratorMeta (V key ascii num str flag unpack repack)
open Objects (ObjectId Object Descriptor)
open Objects.Assign (indexKey lengthKey)
open Objects.Arrays (maxLength)
open DescriptorScripts (Store root)
open AnnexProperty (allowed permit)

open Objects.Arrays (literal literal_length literal_slot slot)
open Objects.Arguments (initial_index atIndex)
open ArgumentProbes (localObject activation_length)
open ArgumentScripts (calleeKey own_other)

def proto := ArgumentProbes.initial.nodes.length
def initial := (ArgumentProbes.initial.allocate {prototype := some root}).2

inductive Argument where
  | number (n : Nat)
  | text (s : Text)
  | holes (count : Nat)
  deriving DecidableEq, Lean.ToExpr

def gaps (n : Nat) : Objects.Arrays.Slots := List.replicate n none

def one (h : Store) : Argument → Option (V × Store)
  | .number n => some (num n,h)
  | .text s => some (.primitive (.text s),h)
  | .holes n => do
    let o ← literal (some proto) (gaps n)
    let (id,t) := h.allocate o
    pure (.object id,t)

inductive Evaluated (h : Store) : Argument → V × Store → Prop where
  | number : Evaluated h (.number n) (num n,h)
  | text : Evaluated h (.text s) (.primitive (.text s),h)
  | array : literal (some proto) (gaps n) = some o →
      Evaluated h (.holes n) (.object (h.allocate o).1,(h.allocate o).2)

theorem one_iff : one h a = some out ↔ Evaluated h a out := by
  constructor
  · intro ok
    cases a with
    | number => cases ok; exact .number
    | text => cases ok; exact .text
    | holes =>
      obtain ⟨_,made,last⟩ := unpack ok
      cases last; exact .array made
  · intro ran
    cases ran with
    | text | number => rfl
    | array made => exact repack made rfl

theorem gap (n i : Nat) : slot (gaps n) i = none := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [gaps,List.replicate_succ]
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem sparse (ok : Evaluated h (.holes n) (v,t)) :
    ∃ i o, v = .object i ∧ h.node i = none ∧ t.node i = some o ∧
      Objects.Arrays.lengthOf o = some (n,true) ∧ o.prototype = some proto ∧
      ∀ k, k < maxLength → o.own (indexKey k) = none := by
  cases ok with
  | array made =>
    obtain ⟨len,parent⟩ := literal_length made
    rw [gaps,List.length_replicate] at len
    refine ⟨_,_,rfl,h.allocate_fresh _,h.node_allocate _,len,parent,?_⟩
    intro k small
    rw [literal_slot made k small,gap]; rfl

def actuals (h : Store) : List Argument → Option (List V × Store)
  | [] => some ([],h)
  | x::xs => do
    let (v,t) ← one h x
    let (vs,u) ← actuals t xs
    pure (v::vs,u)

inductive Actuals : Store → List Argument → List V × Store → Prop
  | nil : Actuals h [] ([],h)
  | cons : Evaluated h x (v,t) → Actuals t xs (vs,u) → Actuals h (x::xs) (v::vs,u)

theorem actuals_iff : actuals h xs = some out ↔ Actuals h xs out := by
  constructor
  · intro ok
    induction xs generalizing h out with
    | nil => cases ok; exact .nil
    | cons x xs ih =>
      obtain ⟨⟨_,_⟩,first,rest⟩ := unpack ok
      obtain ⟨⟨_,_⟩,tail,last⟩ := unpack rest
      cases last; exact .cons (one_iff.mp first) (ih tail)
  · intro steps
    induction steps with
    | nil => rfl
    | cons first _ ih => exact repack (one_iff.mpr first) (repack ih rfl)

theorem Actuals.count (ok : Actuals h xs pair) : pair.1.length = xs.length := by
  induction ok with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

structure Frame where
  heap : Store
  id : ObjectId

def enter (strict : Bool) (h : Store) (vs : List V) : Frame :=
  let (id,t) := h.allocate (localObject strict vs)
  ⟨t,id⟩

def Read (f : Frame) (k : Objects.Key) (v : V) :=
  ∀ call, Objects.Get call f.heap f.id k (.object f.id) 1 (.normal v,f.heap)

theorem length_read (strict : Bool) (h : Store) (vs : List V) :
    Read (enter strict h vs) lengthKey (num vs.length) :=
  fun _ => ⟨_,.own (h.node_allocate (localObject strict vs)) (activation_length strict vs),.data⟩

theorem no_callee (small : i < maxLength) : indexKey i ≠ calleeKey := by
  intro eq
  have index := Objects.Arrays.indexKey_parses small
  rw [eq] at index
  cases index

theorem index_read (strict : Bool) (h : Store) (bound : vs.length ≤ maxLength)
    (small : i < maxLength) (found : atIndex vs i = some v) :
    Read (enter strict h vs) (indexKey i) v := by
  have own : (localObject strict vs).own (indexKey i) = some (Descriptor.fresh v) := by
    rw [localObject,own_other (no_callee small) (by intro eq; cases eq),
      initial_index _ _ _ bound small,found]; rfl
  exact fun _ => ⟨_,.own (h.node_allocate _) own,.data⟩

end JsProof.Test262.ListActuals

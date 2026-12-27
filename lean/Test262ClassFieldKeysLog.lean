import Test262ClassFieldKeysProbe
import Test262ClassStaticOrder

/-!
Compare the live log after the final property probe with a freshly
allocated dense array. Equality is about JS lengths and every own index
in the observed range, not allocation order or pointer identity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.ClassDefinition (Field Pending Captured Filled)
open ClassProcess (Site Runner)
open Classes.Fields (Scalar)

open Objects.Enumerate (create Created created element)
open ClassStatic (factory literals)

def matchesAt (o : Object) (offset : Nat) : List V → Bool
  | [] => true
  | x::xs =>
    decide (o.own (Assign.indexKey offset) = some (.fresh x)) && matchesAt o (offset+1) xs

variable {o : Object} {offset n : Nat} {vs : List V}

theorem index (ok : matchesAt o offset vs = true) (small : n < vs.length) :
    o.own (Assign.indexKey (offset+n)) = (element vs n).map Descriptor.fresh := by
  induction vs generalizing n offset with
  | nil => cases small
  | cons x xs ih =>
    rw [matchesAt,Bool.and_eq_true] at ok
    cases n with
    | zero => exact of_decide_eq_true ok.1
    | succ n =>
      change o.own (Assign.indexKey (offset + (n+1))) = (element xs n).map Descriptor.fresh
      rw [← Nat.add_assoc,Nat.add_right_comm]
      exact ih ok.2 (Nat.lt_of_succ_lt_succ small)

def compare (h : World) (xs : List Text) : Option World := do
  let .object i ← ObjectBox.lookup h "x" | none
  guard (h.extra.arrays.contains i)
  let a ← h.node i
  let vs := literals xs
  let (_,t) ← create factory h vs
  guard (decide (vs.length ≤ Arrays.maxLength))
  guard (decide (Arrays.lengthOf a = some (vs.length,true)))
  guard (matchesAt a 0 vs)
  return t

def Equal (h : World) (i j : ObjectId) :=
  i ≠ j ∧ ∃ a b n, h.node i = some a ∧ h.node j = some b ∧
    Arrays.lengthOf a = some (n,true) ∧ Arrays.lengthOf b = some (n,true) ∧
    ∀ u, u < n → a.own (Assign.indexKey u) = b.own (Assign.indexKey u)

def Compared (h : World) (xs : List Text) (t : World) : Prop :=
  ∃ i j, ObjectBox.lookup h "x" = some (.object i) ∧
    h.extra.arrays.contains i = true ∧ Created factory h (literals xs) j t ∧ Equal t i j

variable {h t : World} {xs : List Text}

theorem compared (ok : compare h xs = some t) : Compared h xs t := by
  obtain ⟨v,ref,ok⟩ := unpack ok
  cases v with
  | primitive | symbol => cases ok
  | object i =>
    obtain ⟨_,array,ok⟩ := unpack ok
    obtain ⟨a,node,ok⟩ := unpack ok
    obtain ⟨⟨j,_⟩,built,ok⟩ := unpack ok
    obtain ⟨_,bounded,ok⟩ := unpack ok
    obtain ⟨_,len,ok⟩ := unpack ok
    obtain ⟨_,dense,done⟩ := unpack ok
    cases done
    have right := created built
    obtain ⟨b,found,_,length,_⟩ := right.length
    refine ⟨i,j,ref,guarded array,right,?_,a,b,_,right.preserves node,found,
      of_decide_eq_true (guarded len),length,?_⟩
    · intro eq
      cases eq
      cases node.symm.trans right.fresh
    · intro u hu
      have small := Nat.lt_of_lt_of_le hu (of_decide_eq_true (guarded bounded))
      obtain ⟨_,here,element⟩ := right.index u small
      cases Option.some.inj (found.symm.trans here)
      have actual := index (guarded dense) hu
      rw [Nat.zero_add] at actual
      exact actual.trans element.symm
end JsProof.Test262.ClassFieldKeys

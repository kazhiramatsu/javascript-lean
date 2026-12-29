import Test262StackDataLiteral
import Test262StackNativeMake

/-!
Represent the harness-built arrays as ordered rows. Check length and both numeric keys in every pair. Constructor labels remain part of the setter's actual string. After each property helper the entire input heap is restored.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackTable
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

open StackProbe (Frame Made make initial depth address object group)
open StackAccess (Render)
open ErrorIdentity (prototypeKey)

open StackNative (Extends noString hasString frameEdit)

open StackAccess (setStack)

open StackGuard (Hooks distinct_home)
open ErrorCause (trial distinct)

open StackData (Spec One Parents Round trip)
open ErrorIdentity (kinds)
open StackNative (Born born Args atPrototype)
abbrev K := ErrorIdentity.Kind

structure Row where
  label : Text
  id : ObjectId

def Row.slots (r : Row) : Arrays.Slots := [some (text r.label),some (.object r.id)]
def Row.array (r : Row) := Arrays.build (some 4) 2 r.slots

def Row.Indexed (r : Row) :=
  Arrays.literal (some 4) r.slots = some r.array ∧
  r.array.own Assign.lengthKey = some (Arrays.lengthDesc 2 true) ∧
  r.array.own (Assign.indexKey 0) = some (.fresh (text r.label)) ∧
  r.array.own (Assign.indexKey 1) = some (.fresh (.object r.id))

theorem index (r : Row) : r.Indexed := ⟨rfl,rfl,rfl,rfl⟩

def metadata (k : K) (i : ObjectId) : Row := ⟨ascii k.name,i⟩
def prototype (k : K) : Row := ⟨ascii k.name ++ ascii ".prototype",atPrototype k⟩

def combine (prefixText : Spec) (label : Text) : Spec :=
  {prefixText with v := prefixText.v ++ label}

def Agrees (x : One) := ∀ label, combine x.expected label = Spec.fresh (x.value ++ label)

theorem agrees : x.expected = Spec.fresh x.value ↔ Agrees x := by
  constructor
  · intro eq label
    rw [eq]; rfl
  · intro ok
    have empty := ok []
    unfold combine Spec.fresh at empty
    rw [List.append_nil,List.append_nil] at empty
    exact empty

structure Verified (h : Store) (x : One) (r : Row) : Prop where
  pair : r.Indexed
  result : ∃ o, Round h r.id o (x.value ++ r.label)
  descriptor : combine x.expected r.label = Spec.fresh (x.value ++ r.label)
  gone : ∃ o, h.node r.id = some o ∧ o.own key = none

theorem verify (eq : Agrees x) (line : Round h r.id o (x.value ++ r.label)) :
    Verified h x r := ⟨index r,⟨_,line⟩,eq r.label,_,line.missing⟩

inductive Visits (h : Store) (x : One) : List Row → Prop where
  | done : Visits h x []
  | more : Verified h x row → Visits h x rows → Visits h x (row::rows)

end JsProof.Test262.StackTable

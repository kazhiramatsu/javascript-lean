import Test262ClassExtendsBound

/-!
Comma expression in the heritage clause. The counter is updated
before reading C and Get(C, "prototype"). Each assertion evaluates
from the final heap, including both prototype chains.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassExtends
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.ClassDefinition (Callable Constructible)
open ClassDefault (Machine Term Observed observe observed_iff)

def beginSequence (n : Nat) : Option Machine :=
  let m := ClassDefault.initial
  let m := {m with heap := put m.heap "calls" (num n)}
  m.define "C" (.base .empty)

def comma (m : Machine) : Option Machine := do
  let h ← ClassDefault.increment m.heap "calls"
  let base ← ClassDefault.objectId h "C"
  let cls ← ({m with heap := h} : Machine).lookup "C"
  guard (decide (base = cls.id))
  let (parent,t) ← ClassBuild.extendsParent h base
  let (layout,w) ← ClassBuild.build t "D" parent
  return m.add "D" (.derived layout cls .default) w

def Sequenced (m next : Machine) :=
  ∃ h base cls parent t layout w,
    ClassDefault.increment m.heap "calls" = some h ∧
    ClassDefault.objectId h "C" = some base ∧ ({m with heap := h} : Machine).lookup "C" = some cls ∧
    base = cls.id ∧ ClassBuild.extendsParent h base = some (parent,t) ∧
    ClassBuild.build t "D" parent = some (layout,w) ∧
    m.add "D" (.derived layout cls .default) w = next

theorem comma_iff {m next : Machine} : comma m = some next ↔ Sequenced m next := by
  constructor
  · intro ok
    obtain ⟨_,effect,ok⟩ := unpack ok
    obtain ⟨_,read,ok⟩ := unpack ok
    obtain ⟨_,found,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,parent,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,child,done⟩ := unpack ok
    cases done
    exact ⟨_,_,_,_,_,_,_,effect,read,found,of_decide_eq_true (guarded same),parent,child,rfl⟩
  · rintro ⟨_,_,_,_,_,_,_,effect,read,found,same,parent,child,rfl⟩
    unfold comma
    refine repack effect (repack read (repack found ?_))
    exact repack (by rw [decide_eq_true same];rfl) (repack parent (repack child rfl))

def observations (m : Machine) (want : Nat) (label : Text) : Option Machine := do
  let m ← observe m (.binding "calls") (.value (num want))
  let m ← observe m (.typeof "D") (.value (.primitive (.text label)))
  let m ← observe m (.prototypeOf "D" false) (.binding "C")
  observe m (.property "C" (key "prototype")) (.prototypeOf "D" true)

def SequenceOK (start want : Nat) (label : Text) (z : World) :=
  ∃ m t, beginSequence start = some m ∧ Sequenced m t ∧
    Observed t (.binding "calls") (.value (num want)) t ∧
    Observed t (.typeof "D") (.value (.primitive (.text label))) t ∧
    Observed t (.prototypeOf "D" false) (.binding "C") t ∧
    Observed t (.property "C" (key "prototype")) (.prototypeOf "D" true) t ∧
    t.heap = z

def sequence (start want : Nat) (label : Text) : Option World := do
  let m ← beginSequence start
  let t ← comma m
  let w ← observations t want label
  return w.heap

theorem sequence_iff {start want : Nat} {label : Text} {z : World} :
    sequence start want label = some z ↔ SequenceOK start want label z := by
  constructor
  · intro ok
    obtain ⟨_,init,ok⟩ := unpack ok
    obtain ⟨_,applied,ok⟩ := unpack ok
    obtain ⟨_,obs,done⟩ := unpack ok
    cases done
    obtain ⟨_,counter,obs⟩ := unpack obs
    obtain ⟨_,label,obs⟩ := unpack obs
    obtain ⟨_,ctor,proto⟩ := unpack obs
    cases (observed_iff.mp counter).1
    cases (observed_iff.mp label).1
    cases (observed_iff.mp ctor).1
    cases (observed_iff.mp proto).1
    exact ⟨_,_,init,comma_iff.mp applied,observed_iff.mp counter,observed_iff.mp label,
      observed_iff.mp ctor,observed_iff.mp proto,rfl⟩
  · rintro ⟨_,_,init,applied,counter,label,ctor,proto,rfl⟩
    exact repack init (repack (comma_iff.mpr applied) (repack (repack
      (observed_iff.mpr counter) (repack (observed_iff.mpr label) (repack
        (observed_iff.mpr ctor) (observed_iff.mpr proto)))) rfl))
end JsProof.Test262.ClassExtends

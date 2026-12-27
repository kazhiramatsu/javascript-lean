import Test262ClassAccessorKeysObserve

/-!
The two for statements contain no test and have an unconditional
unlabelled break after the respective getter and setter operation. Each
initializer creates a new class, with its own allocation and accessor.
The null-prototype object's identity is stored in the same environment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassAccessorKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open ClassStatic (StateAfter)
open JsProof.Test262.Runtime (Lexeme)

def one (h : World) (label : Text) (shared : Bool) (kind : ClassStatic.Kind) :
    Option Stage := do
  let s ← start "C" h
  let k ← member s.heap label
  let u ← install s shared kind k
  return u.publish

def Single (h : World) (label : Text) (shared : Bool) (kind : ClassStatic.Kind) (t : Stage) :=
  ∃ s k u, Started "C" h s ∧ Membership s.heap label k ∧ Installed s shared kind k u ∧
    t = u.publish

def loops (p : Program) (h : World) (a b : Text) : Option World := do
  let s ← one (empty h) a p.getter.shared .getter
  let w ← observe p s true
  let t ← one w b p.setter .setter
  assign p t

def Loops (p : Program) (h : World) (a b : Text) (z : World) :=
  ∃ s w t, Single (empty h) a p.getter.shared .getter s ∧ Observed p s true w ∧
    Single w b p.setter .setter t ∧ Assigned p t z

variable {p : Program} {s : Stage} {h z : World} {a b : Text} {shared : Bool}
  {kind : ClassStatic.Kind}

theorem single_iff : one h a shared kind = some s ↔ Single h a shared kind s := by
  constructor
  · intro ok
    obtain ⟨_,built,ok⟩ := unpack ok
    obtain ⟨_,key,ok⟩ := unpack ok
    obtain ⟨_,defined,done⟩ := unpack ok
    cases done
    exact ⟨_,_,_,started_iff.mp built,member_iff.mp key,install_iff.mp defined,rfl⟩
  · rintro ⟨_,_,_,built,key,defined,rfl⟩
    exact repack (started_iff.mpr built)
      (repack (member_iff.mpr key) (repack (install_iff.mpr defined) rfl))

theorem loops_iff : loops p h a b = some z ↔ Loops p h a b z := by
  constructor
  · intro ok
    obtain ⟨_,first,ok⟩ := unpack ok
    obtain ⟨_,read,ok⟩ := unpack ok
    obtain ⟨_,second,write⟩ := unpack ok
    exact ⟨_,_,_,single_iff.mp first,observed_iff.mp read,single_iff.mp second,
      assigned_iff.mp write⟩
  · rintro ⟨_,_,_,first,read,second,write⟩
    exact repack (single_iff.mpr first) (repack (observed_iff.mpr read)
      (repack (single_iff.mpr second) (assigned_iff.mpr write)))
end JsProof.Test262.ClassAccessorKeys

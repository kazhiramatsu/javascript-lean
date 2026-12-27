import Test262ClassPrivateMembersInstall
import ObjectEffects

/-!
The installed private setter executes this._v = v. A verified miss
in ordinary property search permits a fresh data write. The full
ordinary Set relation follows for any accessor dispatcher.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateMembers
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Legacy (Side)

def store (h : World) (i : ObjectId) (d : Datum) : Option World := do
  guard (decide (search h i backing h.nodes.length = some none))
  let (.normal true,t) ← writeData h backing (.primitive d) (.object i) | none
  return t

def Stored (h : World) (i : ObjectId) (d : Datum) (t : World) :=
  Search h i backing h.nodes.length none ∧
    WriteData h backing (.primitive d) (.object i) (.normal true,t)

def setter : Classes.Apply := fun _ i d h => do
  let t ← store h i d
  return (.normal .undef,t)

variable {h t : World} {i fn : ObjectId} {d : Datum} {a : Address}

theorem store_iff : store h i d = some t ↔ Stored h i d t := by
  constructor
  · intro ok
    obtain ⟨_,checked,ok⟩ := unpack ok
    obtain ⟨⟨tag,_⟩,wrote,done⟩ := unpack ok
    cases tag with
    | typeError | throwValue => cases done
    | normal b =>
      cases b <;> cases done
      exact ⟨search_iff.mpr (of_decide_eq_true (guarded checked)),writeData_iff.mpr wrote⟩
  · rintro ⟨miss,wrote⟩
    unfold store
    exact repack (by rw [decide_eq_true miss.run];rfl) (repack (writeData_iff.mp wrote) rfl)

theorem Stored.set (ok : Stored h i d t) (call : Calls Memory) :
    Set call h i backing (.primitive d) (.object i) h.nodes.length (.normal true,t) :=
  ⟨none,ok.1,.absent ok.2⟩

theorem Stored.commit (ok : Stored h i d t) : Commit h backing (.primitive d) (.object i) t := by
  rcases ok.2.effects with bad | ⟨_,effect,done⟩
  · cases bad
  · cases done
    exact effect

theorem Stored.frame (ok : Stored h i d t) :
    t.extra = h.extra ∧ ∃ o u e c, h.node i = some o ∧ t.node i = some u ∧
      u.own backing = some (.data (.primitive d) true e c) ∧ u.own name = o.own name := by
  obtain ⟨same,_,o,u,e,c,eq,before,after,hit,_,_,_,_,other,_⟩ := ok.commit.frame
  cases eq
  exact ⟨same,o,u,e,c,before,after,hit,other name (by decide)⟩

theorem Stored.kept (ok : Stored h i d t) (a : Address) :
    Classes.findSlot t a = Classes.findSlot h a := by
  rw [Classes.findSlot,Classes.findSlot,ok.frame.1]

theorem setter_iff (slot : Classes.findSlot h a = some (.setter fn)) :
    Classes.privateWrite setter h a d = some (.normal d,t) ↔ Stored h a.receiver d t := by
  rw [Classes.privateWrite,slot,← store_iff]
  dsimp only
  cases made : store h a.receiver d with
  | none =>
    have failed : setter fn a.receiver d h = none := by rw [setter,made];rfl
    rw [failed]
    constructor <;> intro impossible <;> cases impossible
  | some next =>
    have done : setter fn a.receiver d h = some (.normal .undef,next) :=
      by rw [setter,made];rfl
    rw [done]
    constructor <;> intro eq <;> cases eq <;> rfl
end JsProof.Test262.ClassPrivateMembers

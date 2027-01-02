import FlowClassStringCall
import FlowClassConfirm
import FlowClassLinearScope
import Test262StringGuard

/-! Resolve the String method first, then the actual inherited call property. A getter that throws cannot certify either read. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringGuard.GuardFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms Cell)
open StringScripts (World)
open StringScripts.StringFlow (V Code fire fires)
open StringRegExp (Realm)
open PrimitiveHome (key)
abbrev CallCode := Flow.Linear.Code Realm

open Flow.OrdinaryAccess (get get_iff)

def member (i : ObjectId) (k : Key) (j : ObjectId) : Code Unit :=
  (get fire i k (.object i) 3).bind fun out => expectTrue (decide (out = .normal (.object j)))

theorem member_iff {i k j h t} :
    Runs machine (member i k j) h () t ↔
      Get StringScripts.getter h i k (.object i) 3 (.normal (.object j),h) ∧ t = h := by
  rw [member,Runs.bind_iff]
  constructor
  · rintro ⟨out,s,read,check⟩
    obtain ⟨eq,last⟩ := (Confirms.test ..).run.mp check
    cases of_decide_eq_true eq
    have seen := Objects.get_iff.mpr ((get_iff fires ..).mp read)
    have inert {receiver d} (r : Read StringScripts.getter h receiver d (.normal (.object j),s)) :
        s = h := by cases r <;> rfl
    have same : s = h := by
      obtain ⟨_,_,found⟩ := seen
      exact inert found
    cases same
    exact ⟨seen,last⟩
  rintro ⟨found,rfl⟩
  exact ⟨_,_,(get_iff fires ..).mpr (Objects.get_iff.mp found),
    (Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def resolve (m : Method) : Code Unit :=
  (member 13 m.property 25).bind fun _ => member 25 (key "call") 27

theorem resolve_iff {m h t} :
    Runs machine (resolve m) h () t ↔ Methods m h ∧ t = h := by
  rw [resolve,Runs.bind_iff]
  constructor
  · rintro ⟨_,s,a,b⟩
    obtain ⟨one,rfl⟩ := member_iff.mp a
    obtain ⟨two,last⟩ := member_iff.mp b
    exact ⟨⟨listed m,StringPosition.listed 2 rfl,one,two⟩,last⟩
  rintro ⟨⟨_,_,a,b⟩,rfl⟩
  exact ⟨_,_,member_iff.mpr ⟨a,rfl⟩,member_iff.mpr ⟨b,rfl⟩⟩

end JsProof.Test262.StringGuard.GuardFlow

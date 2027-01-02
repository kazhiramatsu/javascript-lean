import FlowClassFactoryEnter
import FlowClassStringVisitMembers

/-! Declare the constructor, store its binding, and replace its prototype with the existing base object. The new expression subsequently reads the prototype from the updated heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringVisit.VisitFlow
open Objects
open Objects.Strings
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist insisting expectTrue Confirms)
open StringScripts (State World getter proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate fire fires)
open StringCalls (remember)
open StringFactory (keys)

open Flow.ConstructorPair (pair pair_iff prototype prototype_iff)

def bindAs (name : String) (i : ObjectId) : Code Unit :=
  .read fun h => .write (remember name (.object i) h) (.done ())

def constructor (c : Child) (base : ObjectId) : Code ObjectId :=
  (pair keys 0).bind fun ids =>
  (bindAs c.fnName ids.1).bind fun _ =>
  (Flow.MemberWrite.put fire ids.1 keys.prototype (.object base) .assignment).bind fun _ =>
    .done ids.1

theorem constructor_iff {c base h fn t} :
    Runs machine (constructor c base) h fn t ↔
    ∃ old r, Factory.declare keys 0 h = (fn,old,r) ∧
      Member.Wrote getter (remember c.fnName (.object fn) r) fn keys.prototype
        (.object base) .assignment t := by
  rw [constructor,Runs.bind_iff]
  constructor
  · rintro ⟨⟨a,b⟩,r,made,tail⟩
    obtain ⟨_,_,saved,rest⟩ := Runs.bind_iff.mp tail
    rw [bindAs,Runs.read_iff,Runs.write_iff] at saved
    cases saved
    obtain ⟨_,_,put,done⟩ := Runs.bind_iff.mp rest
    cases done
    exact ⟨b,r,pair_iff.mp made,(Flow.MemberWrite.put_iff fires).mp put⟩
  rintro ⟨old,r,made,wrote⟩
  exact ⟨(fn,old),r,pair_iff.mpr made,.bind (.read (.write .done))
    (.bind ((Flow.MemberWrite.put_iff fires).mpr wrote) .done)⟩

def instanceOf (c : Child) (base fn : ObjectId) : Code ObjectId :=
  (prototype getter keys fn).bind fun parent =>
  insist (decide (parent = base)) <|
  (allocate (Factory.instanceNode parent)).bind fun i =>
  (bindAs c.localName i).bind fun _ => .done i

theorem instance_iff {c base fn h i t} :
    Runs machine (instanceOf c base fn) h i t ↔
    ∃ u v, Factory.Read getter keys h fn base u ∧ u.allocate (Factory.instanceNode base) = (i,v) ∧
      t = remember c.localName (.object i) v := by
  rw [instanceOf,Runs.bind_iff]
  constructor
  · rintro ⟨p,u,read,rest⟩
    obtain ⟨same,rest⟩ := insisting.mp rest
    cases of_decide_eq_true same
    obtain ⟨x,v,made,tail⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,_,saved,done⟩ := Runs.bind_iff.mp tail
    rw [bindAs,Runs.read_iff,Runs.write_iff] at saved
    cases saved
    cases done
    exact ⟨u,v,prototype_iff.mp read,allocate_iff.mp made,rfl⟩
  rintro ⟨u,v,read,made,rfl⟩
  exact ⟨base,u,prototype_iff.mpr read,insisting.mpr ⟨decide_eq_true rfl,
    .bind (allocate_iff.mpr made) (.bind (.read (.write .done)) .done)⟩⟩

end JsProof.Test262.StringVisit.VisitFlow

import FlowClassEscapeBuild

/-! Three constructions in sequence. The final deletion and read
    share the last returned object, even when querying a different index. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ArgumentEscape.EscapeFlow
open Objects DescriptorScripts
open Values (Text)
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open ArgumentScripts.MapFlow (Code)

def check (i : ObjectId) (k : Key) (n : Nat) (matchExpected : Bool) : Code Unit :=
  (get i k).bind fun v => insist (decide (strictEq v (num n) = matchExpected)) (.done ())

theorem check_iff {i k n b h t} :
    Runs machine (check i k n b) h () t ↔
    ∃ x, Gets h i k x ∧ strictEq x (num n) = b ∧ t = h := by
  rw [check,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨v,u,read,done⟩
    obtain ⟨value,rfl⟩ := got.mp read
    obtain ⟨valid,last⟩ := Flow.Linear.insisting.mp done
    cases last
    exact ⟨_,value,of_decide_eq_true valid,rfl⟩
  · rintro ⟨v,read,test,rfl⟩
    exact ⟨v,_,got.mpr ⟨read,rfl⟩,Flow.Linear.insisting.mpr ⟨decide_eq_true test,.done⟩⟩

def see (strict : Bool) (s : Text) (ns : List Nat) (k : Key) (n : Nat) :=
  (build strict s ns).bind fun i => check i k n true

theorem see_iff {strict s ns k n h t} :
    Runs machine (see strict s ns k n) h () t ↔ Saw strict h s ns k n t := by
  rw [see,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨i,u,built,ok⟩
    obtain ⟨v,read,same,rfl⟩ := check_iff.mp ok
    exact ⟨_,_,build_iff.mp built,read,same⟩
  · rintro ⟨i,x,built,read,same⟩
    exact ⟨_,_,build_iff.mpr built,check_iff.mpr ⟨_,read,same,rfl⟩⟩

def removeAndRead (strict : Bool) (p : Construction) : Code Unit :=
  (build strict p.marker p.keptArgs).bind fun i =>
  (requireWrite (Flow.OrdinaryAccess.remove i (Assign.indexKey p.deleted))).bind fun _ =>
  check i (Assign.indexKey p.queried) p.unexpected false

theorem removed_iff {strict p h t} :
    Runs machine (removeAndRead strict p) h () t ↔ Removed strict p h t := by
  rw [removeAndRead,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨i,u,built,tail⟩
    obtain ⟨⟨⟩,after,deleted,ok⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨v,read,diff,rfl⟩ := check_iff.mp ok
    exact ⟨_,_,_,build_iff.mp built,(Flow.OrdinaryAccess.remove_iff ..).mp
      (updated.mp deleted),read,diff⟩
  · rintro ⟨i,u,x,built,deleted,read,diff⟩
    exact ⟨_,_,build_iff.mpr built,Flow.Runs.bind_iff.mpr
      ⟨(),t,updated.mpr ((Flow.OrdinaryAccess.remove_iff ..).mpr deleted),
        check_iff.mpr ⟨_,read,diff,rfl⟩⟩⟩

def constructions (strict : Bool) (p : Construction) :=
  (see strict p.marker p.sizeArgs Assign.lengthKey p.expectedSize).bind fun _ =>
  (see strict p.marker p.readArgs (Assign.indexKey p.index) p.wanted).bind fun _ =>
  removeAndRead strict p

theorem sequence_iff {strict p t} :
    Runs machine (constructions strict p) ArgumentEscape.initial () t ↔
      p.Sequence strict t := by
  rw [constructions,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,a,first,tail⟩
    obtain ⟨⟨⟩,b,second,last⟩ := Flow.Runs.bind_iff.mp tail
    exact ⟨_,_,see_iff.mp first,see_iff.mp second,removed_iff.mp last⟩
  · rintro ⟨a,b,first,second,last⟩
    exact ⟨(),a,see_iff.mpr first,Flow.Runs.bind_iff.mpr
      ⟨(),b,see_iff.mpr second,removed_iff.mpr last⟩⟩

end JsProof.Test262.ArgumentEscape.EscapeFlow

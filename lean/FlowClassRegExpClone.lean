import FlowClassRegExpCopyChoice

/-! The returned preparation request supplies the next pattern
    and flags, including explicit override flags. Create the second
    receiver only after that choice succeeds. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCopy.CopyFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Values (Text)
open RegExpModifier (Source Entered ctorName entered createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff scopeAfter reconstruct)
open RegExpMatch.AccessFlow (check_effect checked)
open RegExpContext (Literal)
open RegExpContext.ContextFlow (Plan heapCell)
open StringScripts (World State matchKey)
open StringScripts.StringFlow (Code OutcomeCode V)
open StringFlags (Realm Scope original)

def Direct (r : Realm) (x : Request) (a : Pair) : Prop :=
  ctorName.Read r.heap ∧
    createRx r x.origin = some (a.first,a.i,a.intermediate) ∧
    ctorName.Read a.intermediate.heap ∧
    createRx a.intermediate x.copy = some (a.second,a.j,a.final)

theorem Direct.records {r x a} (d : Direct r x a) (mark : Native r.heap) :
    copied r x = some a := by
  obtain ⟨first,src,lookup,dst⟩ := d
  rw [copied,checked.mpr first]
  dsimp only
  rw [src]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [checked.mpr lookup,mark.read (entered src)]
  rw [Bool.true_and,ite_eq_left rfl,dst]
  rfl

def complete (p : Literal) (i : ObjectId) :
    Objects.Completion RegExpDispatch.Choice → Plan Pair
  | .normal (.prepare (.primitive (.text s)) (.primitive (.text f))) => .read fun u =>
    (createPlan ⟨⟨s,some f⟩,false⟩).bind fun y => .read fun t =>
      .done ⟨p,i,u,y.1,y.2,t⟩
  | _ => .blocked "expected a prepared copy"

def clone (arg : Code Unit) (x : Request) : Plan Pair :=
  name.bind fun _ => (createPlan x.origin).bind fun b =>
    (choose arg .construct b.2 x.origin.x.pattern x.flags).bind (complete b.1 b.2)

theorem clone_iff {arg seen r x a t} (rep : Represents arg seen) (mark : Native r.heap) :
    Runs machine (clone arg x) r a t ↔
      Direct r x a ∧ seen a.intermediate.heap ∧ a.final = t := by
  constructor
  · intro hit
    obtain ⟨_,_,first,rest⟩ := Runs.bind_iff.mp hit
    obtain ⟨found,start⟩ := name_iff.mp first
    rw [start] at rest
    obtain ⟨⟨p,i⟩,u,ran,rest⟩ := Runs.bind_iff.mp rest
    have src := create_iff.mp ran
    have choice : Selected x u i := selected (code (entered src)) (mark.read (entered src))
    obtain ⟨reply,w,picked,done⟩ := Runs.bind_iff.mp rest
    obtain ⟨again,valid,answer,eq⟩ := (choose_iff rep choice).mp picked
    rw [answer,eq] at done
    change Runs machine (Flow.Plan.read _) u _ _ at done
    obtain ⟨⟨q,j⟩,_,part,observe⟩ := Runs.bind_iff.mp (Runs.read_iff.mp done)
    rw [Runs.read_iff] at observe
    cases observe
    exact ⟨⟨found,src,again,create_iff.mp part⟩,valid,rfl⟩
  rintro ⟨⟨found,src,again,dst⟩,valid,rfl⟩
  have choice : Selected x a.intermediate a.i :=
    selected (code (entered src)) (mark.read (entered src))
  exact .bind (name_iff.mpr ⟨found,rfl⟩) (.bind (create_iff.mpr src)
    (.bind ((choose_iff rep choice).mpr ⟨again,valid,rfl,rfl⟩)
      (.read (.bind (create_iff.mpr dst) (.read .done)))))

end JsProof.Test262.RegExpCopy.CopyFlow

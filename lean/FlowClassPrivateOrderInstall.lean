import FlowClassPrivateFieldsHolder
import FlowClassStampSetup
import Test262ClassPrivateOrderRealm

/-! Class setup is independent of the source of the destructuring value.
    An uninitialized derived this does not even have a private address. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateOrder.OrderFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key num)
open Classes (Address)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)

variable {h t : World} {a : Address} {s : Subject}
open ClassPrivateFields.FieldFlow (methodOwner owner_iff)

def beginAt (d : Bool) : ProgramStep (Option Address) :=
  fetch (fun h => Classes.lookup "C" h.extra.classes) fun cls =>
  if d then .done none else
  (methodOwner cls.proto "m").bind fun owner =>
  (expect owner cls.ctor).bind fun _ =>
  (ClassPrivateFields.FieldFlow.allocate {}).bind fun i =>
  let a : Address := ⟨i,owner,"field"⟩
  (witness fun h => Classes.findSlot h a = none).bind fun _ => .done (some a)

theorem begin_iff {d target} :
    Runs machine (beginAt d) h target t ↔ Entered h d target t := by
  rw [beginAt,fetch_iff]
  constructor
  · rintro ⟨cls,linked,more⟩
    refine ⟨cls,linked,?_⟩
    cases d with
    | true => cases more;exact ⟨rfl,rfl⟩
    | false =>
      obtain ⟨_,_,resolved,more⟩ := Runs.bind_iff.mp more
      obtain ⟨_,_,method,code,rfl,rfl⟩ := owner_iff.mp resolved
      obtain ⟨⟨⟩,_,checked,more⟩ := Runs.bind_iff.mp more
      obtain ⟨owner,rfl⟩ := expect_iff.mp checked
      rw [ClassPrivateFields.FieldFlow.allocate,allocate_step] at more
      obtain ⟨missing,last⟩ := (claim_bind (witness_iff _)).mp more
      cases last
      exact ⟨_,_,method,code,owner,missing,rfl,rfl⟩
  · rintro ⟨cls,linked,rest⟩
    refine ⟨cls,linked,?_⟩
    cases d with
    | true =>
      obtain ⟨rfl,rfl⟩ := rest
      exact .done ..
    | false =>
      obtain ⟨_,_,method,code,owner,missing,rfl,rfl⟩ := rest
      exact Runs.bind_iff.mpr ⟨_,_,owner_iff.mpr ⟨_,_,method,code,rfl,rfl⟩,Runs.bind_iff.mpr
        ⟨(),_,expect_iff.mpr ⟨owner,rfl⟩,allocate_step.mpr
          ((claim_bind (witness_iff _)).mpr ⟨missing,.done ..⟩)⟩⟩

def setup (s : Subject) : ProgramStep (Option Address) :=
  (Classes.StampFlow.setup s.classes).bind fun _ => beginAt s.derivedStart

theorem enter_iff {target} : Runs machine (setup s) initial target t ↔ Enter s target t := by
  rw [setup,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,built,entered⟩
    exact ⟨_,Classes.StampFlow.setup_iff.mp built,begin_iff.mp entered⟩
  · rintro ⟨_,built,entered⟩
    exact ⟨(),_,Classes.StampFlow.setup_iff.mpr built,begin_iff.mpr entered⟩

end JsProof.Test262.ClassPrivateOrder.OrderFlow

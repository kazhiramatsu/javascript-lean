import FlowClassPrivateSharedAccess
import Test262ClassPrivateSharedCheck

/-! Check each instance, resolving the function through its private
    address and again through the inherited public accessor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateShared.SharedFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open ClassPrivateMembers (Observed)
open ClassPrivateMembers.MemberFlow (visible visible_iff publicRead public_iff)
open Flow (Runs)
open Flow.ObjectEffect (normal normal_iff)

def select (inside : Bool) (site : Site) (i : ObjectId) :=
  if inside then slotValue (site.addr i) (.object site.fn)
  else getter i (key "ref") (.object site.fn)

theorem select_iff (inside site i) :
    Claim (select inside site i) (fun h => Selected inside site h i) := by
  cases inside
  · exact getter_iff ..
  · exact slot_iff ..

def callableAt (id : ObjectId) : ProgramStep Unit :=
  .read fun h =>
  if (Classes.lookup id h.extra.functions).isSome then .done ()
  else witness fun h => (Classes.lookup id h.extra.generators).isSome = true

theorem callableAt_iff (id) : Claim (callableAt id) (fun h => Callable h id) := by
  intro h t
  dsimp only
  rw [callableAt,Runs.read_iff,← callable_iff,callable]
  cases (Classes.lookup id h.extra.functions).isSome with
  | true => rw [ite_eq_left rfl,Runs.done_iff,and_iff_right rfl,Bool.true_or,and_iff_right rfl]
  | false =>
    rw [ite_eq_right (by decide)]
    exact witness_iff _

def inspect (s : Script) (site : Site) (i : ObjectId) :=
  both (visible i s.ownThis) <|
  both (callableAt site.fn) <|
  both (witness fun _ => s.typeName = .text (FunctionMetadata.ascii "function"))
    (both (select true site i) (select false site i))

theorem inspect_iff (s site i) :
    Claim (inspect s site i) (fun h => Inspected s site h i) :=
  both_iff (visible_iff ..) (both_iff (callableAt_iff _)
    (both_iff (witness_iff _) (both_iff (select_iff ..) (select_iff ..))))


end JsProof.Test262.ClassPrivateShared.SharedFlow

import FlowIntrinsicPath
import FlowIntrinsicPublish
import FlowObjectAccept
import Test262IntrinsicIntegrity

/-!
Resolve a query subject, distinguishing a primitive from an allocated
object. The Function.constructor path permits two objects in the lookup.
An inherited data read must return the same Function object as the
global read. It cannot be supplied by a successful getter callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicIntegrityComposition
open Objects IntrinsicIntegrity IntrinsicPlans
open IntrinsicOwn (Reads HasSlot Published slot)
open GeneratorMeta (V key flag)
open Flow (Runs)
open Flow.ObjectEffect (normal lift normal_iff)
open Objects.Integrity (Ops ordinary)
variable {S : Type} {sys : Machine S} {h t u : Heap S} {i gl j : ObjectId}
  {k : Key} {v x : V} {p : IntrinsicIntegrity.Program} {subj : Subject}
  {api : API} {usage : Use} {ops : Ops S} {b : Bool}

open IntrinsicTypeComposition (object object_iff follow_iff)

def inheritedRead (i : ObjectId) : Code S Unit :=
  normal (lift (fun h => Objects.get refuse h i (key "constructor") (.object i) 2))
    fun x => ensure (decide (x = .object i))

theorem inherited_iff : Runs sys (inheritedRead i) h () t ↔
    (∀ call, Get call h i (key "constructor") (.object i) 2 (.normal (.object i),h)) ∧ h = t := by
  rw [inheritedRead,normal_iff]
  constructor
  · rintro ⟨_,_,get,check⟩
    obtain ⟨ok,rfl⟩ := ensure_iff.mp check
    cases of_decide_eq_true ok
    obtain ⟨_,path,read⟩ := get_iff.mpr (Runs.action_iff.mp get)
    obtain ⟨rfl,all⟩ := uniform read
    exact ⟨fun call => ⟨_,path,all call⟩,rfl⟩
  · rintro ⟨reads,rfl⟩
    exact ⟨.object i,h,Runs.action_iff.mpr (get_iff.mp (reads refuse)),
      ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def target (gl : ObjectId) : Subject → Code S V
  | .global => .done (.object gl)
  | .scalar d => .done (.primitive d)
  | .intrinsic name => (object gl (key name)).bind fun i => .done (.object i)
  | .prototype name => (object gl (key name)).bind fun base =>
    (object base (key "prototype")).bind fun i => .done (.object i)
  | .functionCtor => (object gl (key "Function")).bind fun i =>
    seq (inheritedRead i) (.done (.object i))

theorem target_iff : Runs sys (target gl subj) h v t ↔ Resolved h gl subj v ∧ h = t := by
  constructor
  · intro ran
    cases subj with
    | global => cases ran; exact ⟨.global,rfl⟩
    | scalar => cases ran; exact ⟨.scalar,rfl⟩
    | intrinsic =>
      obtain ⟨_,seen,last⟩ := follow_iff.mp ran
      cases last
      exact ⟨.intrinsic seen,rfl⟩
    | prototype =>
      obtain ⟨_,seen,more⟩ := follow_iff.mp ran
      obtain ⟨_,proto,last⟩ := follow_iff.mp more
      cases last
      exact ⟨.prototype seen proto,rfl⟩
    | functionCtor =>
      obtain ⟨_,seen,more⟩ := follow_iff.mp ran
      obtain ⟨_,read,last⟩ := seq_iff.mp more
      cases last
      obtain ⟨all,eq⟩ := inherited_iff.mp read
      exact ⟨.functionCtor seen all,eq⟩
  · rintro ⟨path,rfl⟩
    cases path with
    | global | scalar => exact .done
    | intrinsic seen => exact follow_iff.mpr ⟨_,seen,.done⟩
    | prototype seen proto => exact follow_iff.mpr ⟨_,seen,follow_iff.mpr ⟨_,proto,.done⟩⟩
    | functionCtor seen all => exact follow_iff.mpr ⟨_,seen,seq_iff.mpr
        ⟨_,inherited_iff.mpr ⟨all,rfl⟩,.done⟩⟩

theorem resolved_unique (a : Resolved h gl subj v) (b : Resolved h gl subj x) : v = x :=
  (deterministic ((target_iff (sys := system)).mpr ⟨a,rfl⟩) (target_iff.mpr ⟨b,rfl⟩)).1

end JsProof.Test262.IntrinsicIntegrityComposition

import JSitePattern
import JSiteFaultResult

/-!
Descriptor construction on the object results expected from a function
creator. A location alone says nothing about its allocation or callability.
It suffices to preserve the operands of the continuation.
-/
namespace JsProof.JSCert.Typed.FaultCollision
open Concrete Total
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option backward.match.sparseCases false
set_option Elab.async false

def accessor (getter : Bool) (v : E .t_value) : E .t_descriptor :=
  if getter then
    F.descriptor_intro_6 F.None_0 F.None_0 (F.Some_1 v) F.None_0
      (F.Some_1 F.true_0) (F.Some_1 F.true_0)
  else
    F.descriptor_intro_6 F.None_0 F.None_0 F.None_0 (F.Some_1 v)
      (F.Some_1 F.true_0) (F.Some_1 F.true_0)

theorem genuine {v : E .t_value} {i : Nat} (hv : v.val = loc i) (getter : Bool) :
    Safe (accessor getter v) := by
  have ok : v.val.ok = true := by simp [hv,loc,T.ok]
  have arg : readOpt T.acc? (F.Some_1 v).val = some (some (some i)) := by
    have h : (F.Some_1 v).val = present v.val :=
      Invariant.node_eq (xs:=[v.val]) (k:="Some") r70 (by simp [ok])
    rw [h,hv]
    rfl
  have yesArg : readOpt T.bool? (F.Some_1 F.true_0).val = some (some true) := by
    have h : (F.Some_1 F.true_0).val = present F.true_0.val :=
      Invariant.node_eq (xs:=[F.true_0.val]) (k:="Some") r70 (by simp [total_true_0.2])
    rw [h]
    rfl
  have nilArg {a : Ty} {α : Type} (f : T → Option α) :
      readOpt f (@F.None_0 a).val = some none := by rw [Site.noneVal]; rfl
  have someOk := (total_Some_1 _ ok).2
  have trueOk := (total_Some_1 _ total_true_0.2).2
  have nv := (@total_None_0 .t_value).2
  have nb := (@total_None_0 .t_bool).2
  cases getter
  · exact total_descriptor_intro_6 _ _ _ _ _ _ nv nb nv someOk trueOk trueOk
      _ (nilArg _) _ (nilArg _) _ (nilArg _) _ arg _ yesArg _ yesArg
  · exact total_descriptor_intro_6 _ _ _ _ _ _ nv nb someOk nv trueOk trueOk
      _ (nilArg _) _ (nilArg _) _ arg _ (nilArg _) _ yesArg _ yesArg

theorem cannotSwap {v : E .t_value} {i : Nat} (hv : v.val = loc i) (getter : Bool)
    {a b : E .t_object_loc} {k l : E .t_string} {d : E .t_descriptor}
    {xs ys : E (.seq (.pair .t_propname .t_propbody))}
    (ha : a.val.ok = true) (hk : k.val.ok = true) (hx : xs.val.ok = true)
    (h : F.expr_object_4_4 a k (accessor getter v) xs = F.expr_object_4_4 b l d ys) :
    a = b ∧ k = l ∧ accessor getter v = d ∧ xs = ys := by
  have ok := (genuine hv getter).2
  have raw : (F.expr_object_4_4 a k (accessor getter v) xs).val =
      .node "expr_object_4" [a.val,k.val,(accessor getter v).val,xs.val] :=
    Invariant.node_eq (k:="expr_object_4") (xs:=[a.val,k.val,(accessor getter v).val,xs.val])
      r268 (by simp [ha,hk,ok,hx])
  rw [h] at raw
  have eq := ((Site.node_iff (k:="expr_object_4") (xs:=[b.val,l.val,d.val,ys.val])
    r268 _ _).mp raw).2.1
  simp only [List.cons.injEq,and_true] at eq
  exact ⟨Subtype.ext eq.1.symm,Subtype.ext eq.2.1.symm,Subtype.ext eq.2.2.1.symm,
    Subtype.ext eq.2.2.2.symm⟩

theorem checkedStops {cfg : Input} {s : State} {c : Typed.Context} {o : Typed.Outcome}
    (a : E .t_object_loc) (getter : Bool) :
    ¬ Checked cfg (.expr s c (F.expr_object_4_4 a prop (accessor getter truthValue) rest) o) := by
  intro derived
  have bad : (accessor getter truthValue).val.ok = false := by
    have bad : (accessor getter truthValue).val = .fault "descriptor_intro" := by
      cases getter
      · exact invalid.2
      · exact invalid.1
    rw [bad]; simp [T.ok]
  have h := derived.definedGoal
  simp [defined,stage4 a bad,T.ok] at h

end JsProof.JSCert.Typed.FaultCollision

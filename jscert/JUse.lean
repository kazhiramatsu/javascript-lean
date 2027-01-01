import JChecked
namespace JsProof.JSCert.Typed.Total
open Concrete JsProof.JSCert.Typed.Total.Checked
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def boolValue : Clean .t_value := value_prim_1 (prim_bool_1 true_0)
def emptyValues : Clean (.seq .t_value) := nil_0
def checkedAbnormal (r : Ty) (o : Clean .t_out) : Clean (.reply r) :=
  ⟨abnormal r o.val,(total_abnormal r (atom "value") (goodAtom _) o.val o.property).2.2⟩

def absentAccessor : AccessorArg :=
  ⟨value_prim_1 prim_undef_0, by
    refine ⟨none,?_⟩
    change (op {} "value_prim" [op {} "prim_undef" []]).acc? = some none
    have e : op {} "prim_undef" [] = undef := by rfl
    rw [e]
    simp only [op,undef,T.ok,List.all_cons,List.all_nil,Bool.and_true]
    <;> rfl⟩
def descriptorExample : Clean .t_attributes_accessor :=
  makeAccessor absentAccessor absentAccessor true_0 true_0
#check_failure makeAccessor boolValue absentAccessor true_0 true_0
#check_failure value_prim_1 true_0

theorem rejected_iff {s : Ty} (x : E s) : accept x = none ↔ x.val.ok = false := by
  cases h : x.val.ok <;> simp [accept,h]

theorem unrestricted_false :
    ¬ ∀ (x : E .t_value) (b : E .t_bool), Safe x → Safe b →
        Safe (F.attributes_accessor_intro_4 x x b b) := by
  intro all
  obtain ⟨x,b,hx,hb,err⟩ := invalidAccessor
  have ok := (all x b hx hb).2
  rw [err] at ok
  simp [T.ok] at ok

theorem boolValueClean : boolValue.val.val = yes := by
  change op {} "value_prim" [op {} "prim_bool" [op {} "true" []]] = _
  have a : op {} "true" [] = yes := by rfl
  have c : op {} "prim_bool" [yes] = yes := by
    simp only [op,T.ok,yes,flag,List.all_cons,List.all_nil,Bool.and_true]
    <;> rfl
  rw [a,c]
  simp only [op,T.ok,yes,flag,List.all_cons,List.all_nil,Bool.and_true]
  <;> rfl
end JsProof.JSCert.Typed.Total

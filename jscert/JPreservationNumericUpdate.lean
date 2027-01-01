import JPreservationNumericAccess

/-!
JsPrettyRules.v 1092–1117 and JsInterpreter.v 1695–1725 dispatch
both forms of increment and decrement. Recover the exact operation
and pre/post flag from the guard, even if a candidate functional
operand has not yet been shown to be a canonical atom.
-/
namespace JsProof.JSCert.Typed.Invariant.Numeric
open Concrete Total Total.Heap Window Control Values
open Script.Global (Expression quiet quiet_normal)
open Local (Response Query)
open JsProof.JSCert.Source
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
  {s t l v w a b c : T} {x y z : Number}

open Local (Evaluation Target Write)
open Catch (quad four_ok)
variable {start mid post : St} {k : Opcode}
variable {pre inc : Bool} {entry : St} {opTag : E .t_unary_op}
  {f : E .t_unary} {isPre : E .t_bool} {i j : E .t_number}


def updateName (pre inc : Bool) :=
  if pre then (if inc then "unary_op_pre_incr" else "unary_op_pre_decr")
  else (if inc then "unary_op_post_incr" else "unary_op_post_decr")

def updateOp (pre inc : Bool) := atom (updateName pre inc)
def stepName (inc : Bool) := if inc then "add_one" else "sub_one"
def stepOp (inc : Bool) : E .t_unary := ⟨atom (stepName inc),.unary inc⟩

theorem update_member (pre inc : Bool) : updateName pre inc ∈ prepost := by
  cases pre <;> cases inc <;> decide

def updateTag (pre inc : Bool) : E .t_unary_op :=
  ⟨updateOp pre inc,.unop _ (update_member pre inc)⟩

theorem update_syntax (pre inc : Bool) : Source .t_unary_op (updateOp pre inc) :=
  .unary (update_member pre inc)

theorem valid_update (pre inc : Bool) :
    holds (F.prepost_unary_op_1 (updateTag pre inc)) := by
  cases pre <;> cases inc <;> exact compute_eq r436 (single_ok (goodAtom _)) rfl

theorem not_regular (pre inc : Bool) (eq : opTag.val = updateOp pre inc)
    (hit : holds (F.regular_unary_op_1 opTag)) : False := by
  change op {} "regular_unary_op" [opTag.val] = yes at hit
  rw [eq] at hit
  have bad := (guard_bits (check :=
    !(prepost ++ ["unary_op_delete","unary_op_typeof"]).contains (updateOp pre inc).tag)
    r466 rfl hit).2
  cases pre <;> cases inc <;> cases bad

theorem step_suffix (pre inc : Bool) :
    (updateOp pre inc).tag.endsWith "incr" = inc := by
  cases pre <;> cases inc <;> decide +kernel

theorem step_prefix (pre inc : Bool) :
    (updateOp pre inc).tag.startsWith "unary_op_pre" = pre := by
  cases pre <;> cases inc <;> decide +kernel

theorem enabled_update (pre inc : Bool) :
    holds (F.prepost_op_3 (updateTag pre inc) (stepOp inc) (Branch.bit pre)) := by
  change op {} "prepost_op" [updateOp pre inc,atom (stepName inc),flag pre] = yes
  rw [compute_eq (xs := [updateOp pre inc,atom (stepName inc),flag pre])
      (v := flag (prepost.contains (updateOp pre inc).tag &&
      (atom (stepName inc)).tag == (if (updateOp pre inc).tag.endsWith "incr" then "add_one" else "sub_one") &&
      flag pre == flag ((updateOp pre inc).tag.startsWith "unary_op_pre"))) r435
        (three_ok (goodAtom _) (goodAtom _) (Branch.boolean_clean _)) rfl,
      step_prefix,step_suffix]
  cases pre <;> cases inc <;> rfl

theorem update_parameters (eq : opTag.val = updateOp pre inc)
    (hit : holds (F.prepost_op_3 opTag f isPre)) :
    f = stepOp inc ∧ isPre = Branch.bit pre := by
  change op {} "prepost_op" [opTag.val,f.val,isPre.val] = yes at hit
  rw [eq] at hit
  obtain ⟨ok,allowed⟩ := guard_bits (check := prepost.contains (updateOp pre inc).tag &&
      f.val.tag == (if (updateOp pre inc).tag.endsWith "incr" then "add_one" else "sub_one") &&
      isPre.val == flag ((updateOp pre inc).tag.startsWith "unary_op_pre")) r435 rfl hit
  simp only [Bool.and_eq_true,beq_iff_eq,T.beq_iff] at allowed
  have selected : f.val.tag = stepName inc ∧ isPre.val = flag pre := by
    rw [step_suffix,step_prefix] at allowed
    exact ⟨allowed.1.2,allowed.2⟩
  have valid : f.val.ok = true := by simp only [List.all_cons,Bool.and_eq_true] at ok; exact ok.2.1
  obtain ⟨name,raw,_⟩ := Stored.typed f.property valid
  rw [raw] at selected
  exact ⟨Subtype.ext (raw.trans (congrArg atom selected.1)),Subtype.ext selected.2⟩

end JsProof.JSCert.Typed.Invariant.Numeric

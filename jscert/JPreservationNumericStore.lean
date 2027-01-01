import JPreservationNumericResult
import JPreservationLocalAssignment

/-!
The write in a compound assignment uses the captured reference, the
binary operation's return value and its final state. Neither the reference
nor the right expression is evaluated a second time.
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

theorem store_result (put : Write cfg mid cx a v post)
    (step : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "expr_assign_3'" [result "normal" a,normalOut mid.val v]) :
    out.val = normalOut post.val v := by
  cases at_expr_assign_3' step code (quiet_normal rfl put.state (.value put.value)) with
  | red_expr_assign_3' _ current _ item ref _ tail =>
    obtain ⟨target,seen⟩ := pair_args (unwrap r219 code).2
    obtain ⟨state,stored⟩ := Local.received put.state put.value seen
    rw [show current = mid from Subtype.ext state] at tail
    apply put.force tail
    change op {} _ [(F.res_normal_1 ref).val,op {} "ret" [mid.val,item.val]] = _
    rw [target,stored,compute_eq (v := answer mid.val v) r486
      (both_ok put.state.clean put.value.clean) rfl]
    exact node_eq r220 (both_ok ((Result.normal put.slot).clean put.state)
      (answer_ok put.state (by rw [Value_asVal put.value]; exact put.value)))

theorem after_binary (computed : Response cfg mid cx (binary k x y) (normalOut mid.val v))
    (put : Write cfg mid cx a v post)
    (step : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "expr_assign_3" [result "normal" a,num x,k.raw,answer mid.val (num y)]) :
    out.val = normalOut post.val v := by
  cases at_expr_assign_3 step code (quiet rfl) with
  | red_expr_assign_3_compound_op _ current _ ref tag x₀ y₀ o _ run tail =>
    obtain ⟨target,left,opEq,seen⟩ := quad (unwrap r218 code).2
    obtain ⟨state,right⟩ := read_answer seen
    rw [show current = mid from Subtype.ext state] at run tail
    have ready := computed.force run (by
      change op {} _ [tag.val,x₀.val,y₀.val] = _
      rw [opEq,left,right]
      exact node_eq r225 (three_ok k.source.clean (clean x) (clean y)))
    apply store_result put tail
    change op {} _ [(F.res_normal_1 ref).val,o.val] = _
    rw [target,ready]
    exact node_eq r219 (both_ok ((Result.normal put.slot).clean put.state)
      (Outcome.clean (.terminated put.state (.normal (.value put.value)))))

end JsProof.JSCert.Typed.Invariant.Numeric

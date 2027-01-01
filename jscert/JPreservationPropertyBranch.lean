import JPreservationPropertyPost

/-!
The two addresses in the data case are the original receiver and the
object passed to CanPut. The latter must be the address used for the
descriptor edit. A primitive or an accessor cannot take this route.
-/
namespace JsProof.JSCert.Typed.Invariant.Property
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

open JsProof.JSCert.Source
open Local (Response Query)
open Script.Global (method has_method DescriptorAt own_known atom_clean text_clean bit_out)
variable {word : Values.Text} {base : Objects.Value} {w enum conf : Bool}
  {addr : E .t_object_loc} {key : E .t_string}

open Script.Global (six false_bit)
variable {post : St} {val : E .t_value} {b : E .t_bool}


theorem six_ok {a b c d e f : T} (ha : a.ok = true) (hb : b.ok = true)
    (hc : c.ok = true) (hd : d.ok = true) (he : e.ok = true) (hf : f.ok = true) :
    [a,b,c,d,e,f].all T.ok = true :=
  Bool.and_eq_true_iff.mpr ⟨ha,Catch.five_ok hb hc hd he hf⟩

theorem Update.data (step : Update cfg st cx addr key val b post)
    (p : Present st addr key (.data base true enum conf))
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_object_put_3" [addr.val,addr.val,key.val,val.val,b.val,
      answer st.val (.attr (.data base true enum conf))]) :
    out.val = normalOut post.val emptyRV := by
  cases at_spec_object_put_3 run code (quiet rfl) with
  | red_spec_object_put_3_data_object _ next _ _ ptr name item bit _ _ updated _ build edit cont =>
    obtain ⟨_,eqPtr,eqName,eqVal,eqBit,prior⟩ := six (unwrap r847 code).2
    have same : next = st := Subtype.ext (UniqueGet.returned prior).1
    rw [same,show ptr = addr from Subtype.ext eqPtr,
      show name = key from Subtype.ext eqName,build,show item = val from Subtype.ext eqVal,
      show bit = b from Subtype.ext eqBit] at edit
    have result : updated.val = normalOut post.val yes := step.exact.mp edit
    apply put_tail step.state cont
    change op {} "spec_object_put_5" [updated.val] = _
    rw [result]
    exact node_eq r849 (single_ok (on_clean step.state))
  | red_spec_object_put_3_data_prim _ _ _ prim =>
    exact False.elim (not_primitive p.pointer prim (six (unwrap r847 code).2).1)
  | red_spec_object_put_3_not_data _ first _ _ _ _ _ _ a _ _ desc guard =>
    have prior := (six (unwrap r847 code).2).2.2.2.2.2
    rcases guard with missing | accessor
    · rw [missing] at prior
      exact False.elim (no_missing (a := first) prior)
    · rw [accessor] at prior
      exact False.elim (no_accessor a (read_answer prior).2)

theorem Update.permitted (step : Update cfg st cx addr key val b post)
    (p : Present st addr key (.data base true enum conf))
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_object_put_2"
      [addr.val,addr.val,key.val,val.val,b.val,normalOut st.val yes]) :
    out.val = normalOut post.val emptyRV := by
  cases at_spec_object_put_2 run code (quiet_normal rfl p.state (on_normal _)) with
  | red_spec_object_put_2_false _ next =>
    exact False.elim (off_rejected (st := next) (six (unwrap r846 code).2).2.2.2.2.2)
  | red_spec_object_put_2_true _ next _ recv ptr name item bit _ prior read cont =>
    obtain ⟨eqRecv,eqPtr,eqName,eqVal,eqBit,eqOut⟩ := six (unwrap r846 code).2
    have same : next = st := Subtype.ext (on_read (st := next) (a := F.true_0) eqOut)
    subst next
    have reply := (p.own (cfg := cfg) (cx := cx)).force read (by
      change op {} "spec_object_get_own_prop" [ptr.val,name.val] = _
      rw [eqPtr,eqName]
      exact node_eq r832 (both_ok p.pointer p.name))
    apply step.data p cont
    change op {} "spec_object_put_3" [recv.val,ptr.val,name.val,item.val,bit.val,prior.val] = _
    rw [eqRecv,eqPtr,eqName,eqVal,eqBit,reply]
    exact node_eq r847 (six_ok p.pointer p.pointer p.name step.item_ok
      step.mode_ok (result_ok p.state _))

end JsProof.JSCert.Typed.Invariant.Property

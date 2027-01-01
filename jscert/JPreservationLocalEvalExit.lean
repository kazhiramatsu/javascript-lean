import JPreservationLocalEvalForce
import JPreservationSeriesPlan

/-!
Eval maps normal empty to undefined, retains a normal value and rethrows
a throw value (JsPrettyRules.v 3301–3317, JsInterpreter.v 1974–1989).
A reference or a statement-only transfer is outside this domain.
-/
namespace JsProof.JSCert.Typed.Invariant.Local
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

variable {post next : St} {xs : List T} {bit : Bool}
  {env : E .t_env_loc}
open Script.Global (nil_eq six variables_empty false_bit bit_out)

open Script.Global (arguments spelling atom_clean text_clean functions_empty seven eight)
variable {p : T} {program : E .t_prog} {tail : E (.seq .t_env_loc)}

variable {frame : St} {inner : Ctx} {lex : Path} {text : E .t_string}
variable {c : T}
variable {caller hit : Bool} {src : E .t_string} {task : Expression}

variable {direct : E .t_bool}

variable {r q : T} {record : E .t_res} {word : E .t_value}

inductive EvalExit (s : T) : T → T → Prop where
  | empty : EvalExit s (result "normal" emptyRV) (result "normal" Concrete.undef)
  | value {v : T} (valid : Value s v) : EvalExit s (result "normal" v) (result "normal" v)
  | raised {v : T} (valid : Value s v) : EvalExit s (result "throw" v) (result "throw" v)

theorem EvalExit.before (h : EvalExit s r q) : Result s r := by
  cases h with
  | empty => exact .normal .empty
  | value valid => exact .normal (.value valid)
  | raised valid => exact .raised valid

theorem EvalExit.after (h : EvalExit s r q) : Result s q := by
  cases h with
  | empty => exact .normal (.value (.primitive .undef))
  | value valid => exact .normal (.value valid)
  | raised valid => exact .raised valid

theorem no_empty_slot (slot : (F.resvalue_value_1 word).val = emptyRV) : False := by
  have ok : word.val.ok = true := single_arg (k := "resvalue_value")
    (by rw [show op {} "resvalue_value" [word.val] = _ from slot]; exact atom_clean _)
  obtain ⟨w,eq⟩ : ∃ w, word.val = .val w := Stored.typed word.property ok
  change op {} _ [word.val] = _ at slot
  rw [compute_eq (v := asVal word.val) r485 (single_ok ok) rfl,eq] at slot
  cases slot

theorem EvalExit.normal_value (h : EvalExit st.val r q) (state : StateOK st.val)
    (observed : (F.out_ter_2 post word).val = done st.val r) :
    (F.out_ter_2 post word).val = done st.val q := by
  cases h with
  | empty =>
    have slot := Shape.read_slot (F.resvalue_value_1 word).property .empty state observed
    exact False.elim (no_empty_slot (word := word) slot.2)
  | value | raised => exact observed

theorem EvalExit.normal_empty (h : EvalExit st.val r q) (state : StateOK st.val)
    (blank : F.res_value_1 record = F.resvalue_empty_0)
    (observed : (F.out_ter_2 post record).val = done st.val r) :
    (F.out_ter_2 post (F.value_prim_1 F.undef_0)).val = done st.val q := by
  obtain ⟨same,term⟩ := Sequence.read_result (v := record) observed
  have read : op {} "res_value" [record.val] = emptyRV :=
    (congrArg Subtype.val blank).trans Script.empty_slot
  rw [term,compute_eq (v := r.atN 1) r477 (single_ok (h.before.clean state)) rfl] at read
  cases h with
  | empty =>
    change op {} "out_ter" [post.val,op {} "res_normal"
      [op {} "resvalue_value" [(F.value_prim_1 F.undef_0).val]]] = _
    rw [same,Catch.undefined_value]
    exact emit_value state (.primitive .undef)
  | @value v valid | @raised v valid =>
    have clash : asVal v = emptyRV := read
    obtain ⟨w,eq⟩ : ∃ w, v = .val w := Stored.typed valid.typed valid.clean
    rw [eq] at clash
    cases clash

theorem EvalExit.throwing (h : EvalExit st.val r q) (state : StateOK st.val)
    (tag : F.res_type_1 record = F.restype_throw_0)
    (observed : (F.out_ter_2 post record).val = done st.val r) :
    (F.out_ter_2 post (F.res_throw_1 (F.res_value_1 record))).val = done st.val q := by
  obtain ⟨same,term⟩ := Sequence.read_result (v := record) observed
  have read : op {} "res_type" [record.val] = atom "restype_throw" :=
    (congrArg Subtype.val tag).trans (node_eq (k := "restype_throw") (xs := []) r481 rfl)
  rw [term,compute_eq (v := r.atN 0) r476 (single_ok (h.before.clean state)) rfl] at read
  cases h with
  | empty | value =>
    exact False.elim ((by decide : ("restype_normal" : String) ≠ "restype_throw")
      (T.node.inj read).1)
  | @raised v valid =>
    change op {} "out_ter" [post.val,op {} "res_throw" [op {} "res_value" [record.val]]] = _
    rw [same,term,Catch.throw_value state valid,
      compute_eq (v := result "throw" v) r475 (single_ok valid.clean) rfl]
    exact emit state (.raised valid)

end JsProof.JSCert.Typed.Invariant.Local

import JSourceNamedRoot

/-! The same data-property identifier can be the base of either
    computed or member access. Form a real typed property reference
    before consulting any descriptor on that base object. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open JsProof.Test262

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Typed.Invariant.Control Script
variable {cfg : Input} {st post : E .t_state} {mode w e c : Bool}
  {name word : Text} {v : Objects.Value} {i : Nat}

def Named.variable (valid : Text.Valid name) :=
  F.expr_identifier_1 (HeapReplay.key valid)

def Named.index (valid : Text.Valid name) (key : Text.Valid word) :=
  F.expr_access_2 (Named.variable valid) (F.expr_literal_1 (F.literal_string_1 (HeapReplay.key key)))

def Named.member (valid : Text.Valid name) (key : Text.Valid word) :=
  F.expr_member_2 (Named.variable valid) (HeapReplay.key key)

theorem Named.identifier (valid : Text.Valid name) :
    (Named.variable valid).val = Local.identifier (units name) :=
  node_eq r249 (single_ok (Global.text_clean name))

theorem Named.code (valid : Text.Valid name) (key : Text.Valid word) :
    (Named.index valid key).val = .node "expr_access" [Local.identifier (units name),
      .node "expr_literal" [.node "literal_string" [units word]]] := by
  change op {} "expr_access" [(Named.variable valid).val,
    (F.expr_literal_1 (F.literal_string_1 (HeapReplay.key key))).val] = _
  rw [Named.identifier,PropertyRef.literal_code (k:=HeapReplay.key key) rfl]
  exact node_eq r194 (by simp [Local.identifier,units,T.ok])

theorem Named.strict (h : Named st name v w e c) (mode : Bool) :
    (F.execution_ctx_strict_1 (Global.entry mode)).val = flag mode := by
  change op {} "execution_ctx_strict" [(Global.entry mode).val] = _
  rw [compute_eq (v:=(Global.entry mode).val.atN 3) r189
    (single_ok ((h.context mode).clean h.table.state)) rfl,Local.root_mode]

theorem Named.indexed (h : Named st name (.object i) w e c)
    (project : Projects (Execution.Derives cfg)) (key : Text.Representable word) (mode : Bool) :
    Local.Target cfg st (Global.entry mode) (Named.index h.text.1 key.1).val st
      (PropertyRef.raw i word mode) := by
  rw [Named.code]
  exact PropertyRef.target (h.strict mode) (h.read cfg mode)
    (Local.evaluated h.table.state (h.context mode) project (.literal (.text word key)))

theorem Named.dotted (h : Named st name (.object i) w e c)
    (project : Projects (Execution.Derives cfg)) (key : Text.Representable word) (mode : Bool) :
    Local.Target cfg st (Global.entry mode) (Named.member h.text.1 key.1).val st
      (PropertyRef.raw i word mode) := by
  have source : Typed.Invariant.Source .t_expr (Named.variable h.text.1).val := by
    rw [Named.identifier]
    exact (h.read cfg mode).source
  exact PropertyRef.member_target (k:=HeapReplay.key key.1) rfl key source (h.indexed project key mode)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Named.identifier
#print axioms JsProof.JSCert.Source.Named.code
#print axioms JsProof.JSCert.Source.Named.strict
#print axioms JsProof.JSCert.Source.Named.indexed
#print axioms JsProof.JSCert.Source.Named.dotted

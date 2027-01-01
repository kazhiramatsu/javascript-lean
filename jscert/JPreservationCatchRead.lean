import JPreservationBindExists

/-!
Figure out the throw, heap and address chosen by the try rule from
the input and the equality guards. The payload guard normalizes values.
The explicit uniqueness condition below avoids silently inverting that
non-injective conversion for a Number.
-/
namespace JsProof.JSCert.Typed.Invariant.Catch
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false


variable {s c k v x a b old l head tail y n' : T} {n : Nat}

def Canonical (v : T) : Prop :=
  ∀ raw : E .t_value, asVal raw.val = v → raw.val = v

theorem canonical (h : UniqueRaw v) : Canonical v := by
  rintro ⟨raw,_⟩ eq
  change asVal raw = v at eq
  change raw = v
  cases raw with
  | z i => exact False.elim (h i eq.symm)
  | _ => exact eq

theorem raw_throw (e : normal x = result "throw" v) : x = result "throw" v := by
  unfold normal at e
  split at e
  · exact e
  · have tag := congrArg (fun t : T => (t.atN 0).tag) e
    exact False.elim ((by decide : ("restype_normal" : String) ≠ "restype_throw") tag)

theorem throw_type (hs : StateOK s) (hv : Value s v) :
    op {} "res_type" [result "throw" v] = F.restype_throw_0.val := by
  have name : F.restype_throw_0.val = atom "restype_throw" :=
    node_eq (k := "restype_throw") (xs := []) r481 rfl
  rw [name]
  exact compute_eq r476 (single_ok (Result.clean (.raised hv) hs)) rfl

theorem throw_value (hs : StateOK s) (hv : Value s v) :
    op {} "res_value" [result "throw" v] = v :=
  (compute_eq (k := "res_value") (xs := [result "throw" v]) (v := asVal v)
    r477 (single_ok (Result.clean (.raised hv) hs)) rfl).trans (Value_asVal hv)

theorem read_value (hs : StateOK s) (hv : Value s v) (unambiguous : Canonical v)
    (payload : E .t_value) (test : op {} "res_value" [result "throw" v] =
      op {} "resvalue_value" [payload.val]) : payload.val = v := by
  rw [throw_value hs hv] at test
  have ok := single_arg (k := "resvalue_value") (v := payload.val)
    (by rw [← test]; exact hv.clean)
  apply unambiguous
  rw [compute_eq (v := asVal payload.val) r485 (single_ok ok) rfl] at test
  exact test.symm

theorem read_scope (h : Ready s c k v n) (gets : old = op {} "execution_ctx_lexical_env" [c])
    (alloc : op {} "," [l,a] = op {} "lexical_env_alloc_decl" [s,old])
    (push : l = op {} "::" [head,tail]) :
    a = opened s n ∧ l = chain c n ∧ head = index n := by
  rw [gets,h.lex,h.alloc_pair] at alloc
  have pairEq := pair_args (unwrap r42 alloc).2
  refine ⟨pairEq.2,pairEq.1,?_⟩
  have step := push.symm.trans pairEq.1
  rw [compute_eq (v := ls (head :: tail.args)) r47 (node_inputs step) rfl] at step
  exact (List.cons.inj (T.node.inj step).2).1

theorem request_code (h : Ready s c k v n) (i : E .t_env_loc) (name : E .t_string)
    (p : E .t_value) (ei : i.val = index n) (ek : name.val = k) (ev : p.val = v) :
    (F.spec_env_record_create_set_mutable_binding_5 i name F.None_0 p
      F.throw_irrelevant_0).val = request n k v := by
  change op {} "spec_env_record_create_set_mutable_binding"
    [i.val,name.val,(F.None_0 (a := .t_bool)).val,p.val,F.throw_irrelevant_0.val] = _
  rw [ei,ek,ev,none_eq,flag_skip]
  exact node_eq r699 (five_ok (index_clean n) h.key.clean none_ok h.value.clean no_ok)

theorem scope_lex (h : Ready s c k v n) :
    op {} "::" [index n,c.atN 0] = chain c n :=
  compute_eq r47 (both_ok (index_clean n) ((lexical h.context).clean h.state)) rfl

theorem scope_pair (h : Ready s c k v n) :
    op {} "," [chain c n,opened s n] = op {} "lexical_env_alloc_decl" [s,c.atN 0] := by
  rw [h.alloc_pair]
  exact node_eq r42 (both_ok (chain_clean h.state h.context n) h.open_state.clean)

end JsProof.JSCert.Typed.Invariant.Catch

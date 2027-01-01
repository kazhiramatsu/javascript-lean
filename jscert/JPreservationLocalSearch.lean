import JPreservationLocalGet

/-!
Resolve a name by taking the first successful HasBinding in the chain.
A canonical list is needed to construct a run. For uniqueness it is
insufficient to invert list construction on a *typed* tail by tag alone:
"::" reads its .args. Track exactly that list, retaining the wrapper
only for the derivation.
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

variable {p : E (.request .t_ref)} {r : E (.reply .t_ref)} {q raw : T}
  {xs : List T} {b : Bool}

def Asked (cfg : Input) (st : St) (cx : Ctx) (q k : T) (b : Bool) :=
  Response cfg st cx (.node "spec_env_record_has_binding" [q,k])
    (normalOut st.val (flag b))

theorem Cell.asked (h : Cell st.val l d k free v) : Asked cfg st cx l k true := by
  have ok := (h.contains h.name).mp h.found
  have found := Bool.eq_false_iff.mpr (fun same => ok ((T.beq_iff _ _).mp same))
  have response := h.test (cfg := cfg) (cx := cx) h.name
  rw [bne,found] at response
  exact response

theorem Record.skipped (h : Record st.val l d) (key : Name k) (miss : getKey d k = absent) :
    Asked cfg st cx l k false := by
  have response := h.test (cfg := cfg) (cx := cx) key
  rw [bne,(T.beq_iff _ _).mpr miss] at response
  exact response

def Forced (cfg : Input) (st : St) (cx : Ctx) (k : T) (strict : Bool) (xs : List T) (l : T) :=
  ∀ {raw : T} {p : E (.request .t_ref)} {r : E (.reply .t_ref)},
    raw.args = xs → Execution.Derives cfg (.spec st cx p r) →
    p.val = .node "spec_lexical_env_get_identifier_ref" [raw,k,flag strict] →
    r.val = answer st.val (reference l k strict)

theorem tested_bit {post : St} {a : E .t_bool} {w : Bool}
    (bit : a.val = flag w)
    (seen : (F.out_ter_2 post a).val = normalOut st.val (flag b)) :
    post = st ∧ w = b := by
  change op {} "out_ter" [post.val,op {} "res_normal"
    [op {} "resvalue_value" [op {} "value_prim" [op {} "prim_bool" [a.val]]]]] = _ at seen
  rw [bit,Branch.to_value] at seen
  obtain ⟨s,eq⟩ := Branch.read_bool seen
  have h : flag w = flag b := Branch.read_bool_exact eq
  exact ⟨Subtype.ext s,by injection h with e; injection e with e; injection e⟩

theorem cons_view {a tail : T} (made : op {} "::" [a,tail] = raw)
    (shape : raw.args = q :: xs) : a = q ∧ tail.args = xs ∧ tail.ok = true := by
  have ok : [a,tail].all T.ok = true := by
    cases check : [a,tail].all T.ok with
    | true => rfl
    | false =>
      have bad : op {} "::" [a,tail] = .fault "::" := by simp [op,check]
      rw [← made,bad] at shape
      cases shape
  rw [compute_eq (v := ls (a :: tail.args)) r47 ok rfl] at made
  have h := List.cons.inj ((congrArg T.args made).trans shape)
  exact ⟨h.1,h.2,by simpa using (Bool.and_eq_true_iff.mp (show
    (a.ok && [tail].all T.ok) = true from ok)).2⟩

theorem resolve_bit (h : Place st.val q k) (shape : raw.args = xs)
    (here : b = true → q = l)
    (there : b = false → Forced cfg st cx k strict xs l)
    (step : Execution.Derives cfg (.spec st cx p r))
    (code : p.val = .node "spec_lexical_env_get_identifier_ref_2"
      [q,raw,k,flag strict,normalOut st.val (flag b)]) :
    r.val = answer st.val (reference l k strict) := by
  cases at_spec_lexical_env_get_identifier_ref_2 step code
      (quiet_normal rfl h.state (.value (.primitive (.boolean b)))) with
  | red_spec_lexical_env_get_identifier_ref_cons_2_true _ _ a _ key bit post value chosen =>
    obtain ⟨same,_,name,arg,seen⟩ := Catch.quint (unwrap r768 code).2
    obtain ⟨store,yes⟩ := tested_bit (a := F.true_0) (post := post)
      (w := true) (compute_eq (xs := []) r996 rfl rfl) seen
    rw [← here yes.symm,chosen]
    change op {} "ret" [post.val,op {} "ref_create_env_loc" [a.val,key.val,bit.val]] = _
    rw [store,same,name,arg,h.built]
    exact compute_eq r486 (both_ok h.state.clean (h.clean strict)) rfl
  | red_spec_lexical_env_get_identifier_ref_cons_2_false _ _ _ tail key bit post _ child =>
    obtain ⟨_,chain,name,arg,seen⟩ := Catch.quint (unwrap r768 code).2
    obtain ⟨same,no⟩ := tested_bit (a := F.false_0) (post := post)
      (w := false) Script.Global.false_bit seen
    subst post
    apply there no.symm shape child
    change op {} _ [tail.val,key.val,bit.val] = _
    rw [chain,name,arg]
    have good := node_inputs code
    rw [chain] at good
    simp at good
    exact node_eq r766 (three_ok good.2.1 h.name.clean (Branch.boolean_clean strict))

theorem resolve_test (h : Place st.val q k) (shape : raw.args = xs)
    (checked : Asked cfg st cx q k b) (here : b = true → q = l)
    (there : b = false → Forced cfg st cx k strict xs l)
    (step : Execution.Derives cfg (.spec st cx p r))
    (code : p.val = .node "spec_lexical_env_get_identifier_ref_1" [q,raw,k,flag strict]) :
    r.val = answer st.val (reference l k strict) := by
  cases at_spec_lexical_env_get_identifier_ref_1 step code (quiet rfl) with
  | red_spec_lexical_env_get_identifier_ref_cons_1 test _ _ a tail key bit _ ask child =>
    obtain ⟨same,chain,name,arg⟩ := Catch.quad (unwrap r767 code).2
    have seen := checked.force ask (by
      change op {} _ [a.val,key.val] = _
      rw [same,name]
      exact node_eq r706 (both_ok h.live_key h.name.clean))
    apply resolve_bit h shape here there child
    change op {} _ [a.val,tail.val,key.val,bit.val,test.val] = _
    rw [same,chain,name,arg,seen]
    have good := node_inputs code
    rw [chain] at good
    simp at good
    exact node_eq r768 (Catch.five_ok h.live_key good.2.1 h.name.clean
      (Branch.boolean_clean strict) (normal_ok h.state (.primitive (.boolean b))))

theorem resolve_cons (h : Place st.val q k)
    (checked : Asked cfg st cx q k b) (here : b = true → q = l)
    (there : b = false → Forced cfg st cx k strict xs l) :
    Forced cfg st cx k strict (q :: xs) l := by
  intro raw p r shape step code
  cases at_spec_lexical_env_get_identifier_ref step code (quiet rfl) with
  | red_spec_lexical_env_get_identifier_ref_nil =>
    have empty := (triple (unwrap r766 code).2).1
    have nil : (@F.nil_0 .t_env_loc).val = nilV := compute_eq (xs := []) r321 rfl rfl
    rw [← empty,nil] at shape
    cases shape
  | red_spec_lexical_env_get_identifier_ref_cons _ _ a tail key bit _ child =>
    obtain ⟨cons,name,arg⟩ := triple (unwrap r766 code).2
    obtain ⟨same,chain,good⟩ := cons_view (a := a.val) (tail := tail.val) cons shape
    apply resolve_test h chain checked here there child
    change op {} _ [a.val,tail.val,key.val,bit.val] = _
    rw [same,name,arg]
    exact node_eq r767 (Catch.four_ok h.live_key good h.name.clean
      (Branch.boolean_clean strict))

end JsProof.JSCert.Typed.Invariant.Local

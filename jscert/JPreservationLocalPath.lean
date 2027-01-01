import JPreservationLocalSearch

/-!
An ordered lexical walk, with no assumptions on unused HasBinding
operations. Each examined environment answers without changing state.
This can happen for a declarative environment or for an effect-free
object-environment lookup. No general purity of object lookup is used.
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

def Live (s : T) (xs : List T) := ∀ e ∈ xs, Bound (s.atN 1) e

theorem Live.tail (h : Live s (q :: xs)) : Live s xs :=
  fun e here => h e (.tail _ here)

theorem Live.list (state : StateOK s) (h : Live s xs) :
    Has (.seq .t_env_loc) (ls xs) ∧ (ls xs).ok = true := by
  induction xs with
  | nil =>
    exact ⟨has_op (.group4 .nil_0) .nil (compute_eq (xs := []) r321 rfl rfl),by simp [ls,T.ok]⟩
  | cons q xs rec =>
    obtain ⟨tail,valid⟩ := rec h.tail
    have key := h q (.head _)
    have ty : Has .t_env_loc q := by
      obtain ⟨i,rfl⟩ := state.env_index key
      exact .envId i
    refine ⟨has_op (.group6 .sym47) (.cons ty (.cons tail .nil))
      (compute_eq r47 (both_ok (state.env_clean key) valid) rfl),?_⟩
    simpa [ls,T.ok] using (Bool.and_eq_true_iff.mpr ⟨state.env_clean key,valid⟩)

inductive Search (cfg : Input) (st : St) (cx : Ctx) (k : T) : List T → T → Prop where
  | hit {l : T} {xs : List T} (place : Place st.val l k) (first : Asked cfg st cx l k true) :
      Search cfg st cx k (l :: xs) l
  | skip {q l : T} {xs : List T} (place : Place st.val q k) (miss : Asked cfg st cx q k false)
      (tail : Search cfg st cx k xs l) : Search cfg st cx k (q :: xs) l

theorem Search.place (search : Search cfg st cx k xs l) : Place st.val l k := by
  induction search with
  | hit loc _ => exact loc
  | skip _ _ _ ih => exact ih

theorem Search.force (search : Search cfg st cx k xs l) : Forced cfg st cx k strict xs l := by
  induction search with
  | hit loc yes => exact resolve_cons loc yes (fun _ => rfl) (by intro h; cases h)
  | skip loc no _ ih => exact resolve_cons loc no (by intro h; cases h) (fun _ => ih)

theorem Asked.run {answer : E .t_bool} (h : Asked cfg st cx q k b)
    (place : Place st.val q k) (bit : answer.val = flag b) :
    Execution.Derives cfg (.expr st cx
      (F.spec_env_record_has_binding_2 place.ptr place.key) (F.out_ter_2 st answer)) :=
  (Response.iff h (e := F.spec_env_record_has_binding_2 place.ptr place.key) (node_eq r706 (both_ok place.live_key place.name.clean))).mpr
    (Script.Global.bit_out place.state bit)

def Lookup (st : St) (cx : Ctx) (cfg : Input) (path : E (.seq .t_env_loc))
    (loc : Place st.val l k) (strict : Bool) :=
  Execution.Derives cfg (.spec st cx
    (F.spec_lexical_env_get_identifier_ref_3 path loc.key (Branch.bit strict))
    (F.ret_2 st (loc.ref strict)))

theorem Search.run (search : Search cfg st cx k xs l) (live : Live st.val xs)
    {path : E (.seq .t_env_loc)} (layout : path.val = ls xs) :
    Lookup st cx cfg path search.place strict := by
  induction search generalizing path with
  | @hit l xs h yes =>
    let tail : E (.seq .t_env_loc) := ⟨_,(live.tail.list h.state).1⟩
    have chain : path = F.sym47 h.ptr tail := Subtype.ext
      (layout.trans (compute_eq (v := ls (l :: xs)) r47
        (both_ok h.live_key (live.tail.list h.state).2) rfl).symm)
    rw [chain]
    unfold Lookup
    refine .red_spec_lexical_env_get_identifier_ref_cons _ _ _ _ _ _ _
      (.red_spec_lexical_env_get_identifier_ref_cons_1 _ _ _ _ _ _ _ _
        (Asked.run (answer := F.true_0) yes h (compute_eq (xs := []) r996 rfl rfl))
        (.red_spec_lexical_env_get_identifier_ref_cons_2_true _ _ _ _ _ _ _ _ ?_))
    exact Subtype.ext (h.built strict).symm
  | @skip q l xs h miss _ rec =>
    let tail : E (.seq .t_env_loc) := ⟨_,(live.tail.list h.state).1⟩
    have chain : path = F.sym47 h.ptr tail := Subtype.ext
      (layout.trans (compute_eq (v := ls (q :: xs)) r47
        (both_ok h.live_key (live.tail.list h.state).2) rfl).symm)
    rw [chain]
    unfold Lookup
    exact .red_spec_lexical_env_get_identifier_ref_cons _ _ _ _ _ _ _
      (.red_spec_lexical_env_get_identifier_ref_cons_1 _ _ _ _ _ _ _ _
        (Asked.run (answer := F.false_0) miss h Script.Global.false_bit)
        (.red_spec_lexical_env_get_identifier_ref_cons_2_false _ _ _ _ _ _ _ _
          (rec live.tail (path := tail) rfl)))

theorem Search.resolves (search : Search cfg st cx k xs l) (live : Live st.val xs) :
    Query cfg st cx .t_ref (.node "spec_lexical_env_get_identifier_ref" [ls xs,k,flag strict])
      (answer st.val (reference l k strict)) := by
  let path : E (.seq .t_env_loc) := ⟨_,(live.list search.place.state).1⟩
  refine ⟨⟨F.spec_lexical_env_get_identifier_ref_3 path search.place.key (Branch.bit strict),
    F.ret_2 st (search.place.ref strict),?_,?_,search.run live rfl⟩,
    fun run code => search.force (raw := ls xs) rfl run code⟩
  · exact node_eq r766 (three_ok (live.list search.place.state).2
      search.place.name.clean (Branch.boolean_clean strict))
  · exact compute_eq r486 (both_ok search.place.state.clean (search.place.clean strict)) rfl

end JsProof.JSCert.Typed.Invariant.Local

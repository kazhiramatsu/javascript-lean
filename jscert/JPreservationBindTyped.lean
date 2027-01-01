import JPreservationBindRun

/-!
Concrete witnesses to the sort judgments for the new lexical scope.
The new allocation comes from the lexical_env_alloc_decl primitive.
Both writes are typed by the existing signature of the store operation.
-/
namespace JsProof.JSCert.Typed.Invariant.Catch
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false


variable {s c k v : T} {n : Nat}

theorem Ready.lex (h : Ready s c k v n) :
    op {} "execution_ctx_lexical_env" [c] = c.atN 0 :=
  compute_eq r188 (single_ok (h.context.clean h.state)) rfl

theorem Ready.alloc_pair (h : Ready s c k v n) :
    op {} "lexical_env_alloc_decl" [s,c.atN 0] = pair (chain c n) (opened s n) :=
  (compute_eq (v := allocEnv s (c.atN 0) (envDecl nilV)) r306
    (both_ok h.state.clean ((lexical h.context).clean h.state)) rfl).trans
      (h.alloc.env_alloc (c.atN 0) (envDecl nilV)).1

theorem Ready.has_scope (h : Ready s c k v n) (hs : Has .t_state s)
    (hc : Has .t_execution_ctx c) :
    Has (.pair (.seq .t_env_loc) .t_state) (pair (chain c n) (opened s n)) :=
  has_op (.group4 .lexical_env_alloc_decl_2)
    (.cons hs (.cons (has_op (.group3 .execution_ctx_lexical_env_1)
      (.cons hc .nil) h.lex) .nil)) h.alloc_pair

theorem Ready.caught (h : Ready s c k v n) :
    op {} "execution_ctx_with_lex" [c,chain c n] = caughtCtx c n :=
  compute_eq r192 (both_ok (h.context.clean h.state) (chain_clean h.state h.context n)) rfl

theorem Ready.has_context (h : Ready s c k v n) (hs : Has .t_state s)
    (hc : Has .t_execution_ctx c) : Has .t_execution_ctx (caughtCtx c n) :=
  has_op (.group3 .execution_ctx_with_lex_2) (.cons hc (.cons (.first (h.has_scope hs hc)) .nil))
    h.caught

theorem Ready.has_init (h : Ready s c k v n) (hs : Has .t_state (opened s n)) :
    Has .t_state (written s n k Concrete.undef) :=
  has_op (.group3 .env_record_write_decl_env_5)
    (.cons hs (.cons (.envId n) (.cons h.key.typed (.cons .nondeletable
      (.cons (Value.typed (Value.primitive (s := s) .undef)) .nil)))))
    (write_new h.state h.alloc h.key)

theorem Ready.has_cell (h : Ready s c k v n) (hs : Has .t_state (opened s n)) :
    Has .t_decl_env_record (cell k Concrete.undef) := by
  have hit := written_read h.alloc k Concrete.undef
  have bound : getKey ((written s n k Concrete.undef).atN 1) (index n) ≠ absent := by
    rw [hit]
    intro eq
    exact (by decide : ("env_record_decl" : String) ≠ "None") (T.node.inj eq).1
  have typed : Has .t_env_record (getKey ((written s n k Concrete.undef).atN 1) (index n)) :=
    Has.readEnv (h.has_init hs) (.envId n) bound
  rw [hit] at typed
  exact .declPart typed

theorem Ready.has_written (h : Ready s c k v n) (hs : Has .t_state (opened s n)) :
    Has .t_state (written s n k v) :=
  has_op (.group3 .env_record_write_decl_env_5)
    (.cons (h.has_init hs) (.cons (.envId n) (.cons h.key.typed (.cons .nondeletable
      (.cons h.value.typed .nil))))) (write_assigned h.state h.alloc h.key h.value)

theorem Ready.typed (h : Ready s c k v n) (hs : Has .t_state s)
    (hc : Has .t_execution_ctx c) : Has .t_state (written s n k v) :=
  h.has_written (.second (h.has_scope hs hc))

end JsProof.JSCert.Typed.Invariant.Catch

import JPreservationLocalEvalScope

/-!
The strict eval environment gets a single address. Preparing any number
of variable names (including duplicates) only changes the table at that
address. Old environments and the entire object heap are preserved.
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

theorem FreshEval.available (state : StateOK st.val) (context : Context st.val cx.val) :
    ∃ n, FreshEval st cx n := by
  obtain ⟨i,a⟩ := state.allocation
  exact ⟨i,state,context,a⟩

theorem prepared_env (a : Allocation s n) (xs : List T) (d : T) (free : Bool) :
    let image := prepareVars (index n) free (insertEnv s n (envDecl d)) d xs
    image.1 = insertEnv s n (envDecl image.2) := by
  induction xs generalizing d with
  | nil => rfl
  | cons k xs ih =>
    rw [prepareVars]
    split
    · have save : made (insertEnv s n (envDecl d)) (index n) d k free =
          insertEnv s n (envDecl (seeded d k free)) :=
        Catch.replace_cell a (envDecl d) (envDecl (seeded d k free))
      rw [save]
      exact ih _
    · exact ih _

def freshTable (s : T) (n : Nat) (xs : List T) :=
  (prepareVars (index n) true (Catch.opened s n) nilV xs).2

def initializedEnv (s : T) (n : Nat) (xs : List T) :=
  insertEnv s n (envDecl (freshTable s n xs))

theorem initialized_image (a : Allocation s n) (xs : List T) :
    Allocation (initializedEnv s n xs) (n+1) ∧
    (initializedEnv s n xs).atN 0 = s.atN 0 ∧
    ∀ q, q ≠ index n → getKey ((initializedEnv s n xs).atN 1) q = getKey (s.atN 1) q := by
  refine ⟨a.env_step _,?_⟩
  obtain ⟨m,e,rfl⟩ := a.layout
  refine ⟨rfl,fun q ne => ?_⟩
  exact getKey_other a.environments.1 ne _ _

structure Installed (cfg : Input) (h : FreshEval st cx n) (p : T)
    (xs : List T) (strict : Bool) (post : St) : Prop where
  action : Plan cfg h.store (inEval cx n) p (index n) xs strict false post
  image : post.val = initializedEnv st.val n xs
  table : Record post.val (index n) (freshTable st.val n xs)

theorem FreshEval.bind (h : FreshEval st cx n)
    (declared : EvalDeclarations p xs strict) (names : ∀ k ∈ xs, Name k) :
    ∃ post : St, Installed cfg h p xs strict post := by
  obtain ⟨post,eq,table,run⟩ :=
    h.record.hoist (cfg := cfg) (cx := inEval cx n) names true strict
  refine ⟨post,⟨declared,?_,h.probe,run⟩,
    eq.trans (prepared_env h.alloc xs nilV true),table⟩
  refine ⟨Catch.address n,F.execution_ctx_lexical_env_1 cx,h.head,rfl,?_⟩
  change (op {} _ [cx.val]).ok = true
  rw [h.scope.lex]
  exact (Catch.lexical h.context).clean h.state

variable {h : FreshEval st cx n}

theorem Installed.context (a : Installed cfg h p xs strict post) :
    Context post.val (inEval cx n).val := h.layout.context.later a.action.install.frame

theorem Installed.declared (a : Installed cfg h p xs strict post) (present : k ∈ xs) :
    Cell post.val (index n) (freshTable st.val n xs) k true Concrete.undef :=
  ⟨a.table,(table_semantics h.record.bindings.unique xs h.store.val (index n) k true).1
    present rfl⟩

theorem Installed.resolves (a : Installed cfg h p xs strict post) (present : k ∈ xs)
    (caller : cx.val.atN 3 = flag bit) :
    Resolution cfg post (inEval cx n) k bit (index n) :=
  (a.declared present).shadows a.context (h.inherits.2.trans caller) h.lexical

theorem Installed.untouched (a : Installed cfg h p xs strict post) :
    post.val.atN 0 = st.val.atN 0 ∧ ∀ q, Bound (st.val.atN 1) q →
      getKey (post.val.atN 1) q = getKey (st.val.atN 1) q := by
  rw [a.image]
  obtain ⟨_,objects,temps⟩ := initialized_image h.alloc xs
  exact ⟨objects,fun q hit => temps q (fun eq => h.alloc.future_env (Nat.le_refl n) (eq ▸ hit))⟩

end JsProof.JSCert.Typed.Invariant.Local

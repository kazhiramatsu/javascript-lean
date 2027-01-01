import JPreservationGlobalLaunch

/-! An explicit connection between the raw source tree, add_infos_prog
    and an executable single statement after loop-label annotation. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Global
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {st : St} {cx : Ctx} {l : Ptr} {key : Key}
  {s a b c p q t : T} {u : KeyText} {x : GetRequest} {r : Getter}
  {e : Expression} {o : Out}

variable {file : Prog} {strict : Bool}

def entry (strict : Bool) := F.execution_ctx_initial_1 (Branch.bit strict)
def single (strict : Bool) (stmt : Stmt) :=
  F.prog_intro_2 (Branch.bit strict) (F.sym38 F.nil_0 (F.element_stat_1 stmt))

theorem entry_context (strict : Bool) : Context F.state_initial_0.val (entry strict).val :=
  initial_typed_context (b := Branch.bit strict) (v := strict) rfl

theorem entry_root (strict : Bool) : Root (entry strict) :=
  initial_root (b := Branch.bit strict) (v := strict) rfl

theorem annotation (strict : Bool) (body : T) :
    annotate no [] (one strict body) = one strict (annotate (flag strict) [] body) := by
  cases strict <;> simp [one,program,ls,element,annotate,no,yes,flag,T.beq_iff]

theorem names (strict : Bool) (body : T) :
    collectVars (one strict body) = collectVars body := by
  simp [one,program,ls,element,collectVars,flag]

theorem one_prepare (source : Source .t_stat p) (code : file.val = one strict p) :
    (prepare file).val = one strict (annotate (flag strict) [] p) := by
  change op {} "add_infos_prog" [F.strictness_false_0.val,file.val] = _
  have initial : F.strictness_false_0.val = no := compute_eq (xs := []) r985 rfl rfl
  rw [initial,code]
  rw [compute_eq (v := annotate no [] (one strict p)) r81
    (both_ok Catch.no_ok (one_source strict source).clean) rfl]
  exact annotation strict p

theorem mode (strict : Bool) (source : Source .t_stat p) :
    op {} "prog_intro_strictness" [one strict p] = flag strict :=
  compute_eq r446 (single_ok (one_source strict source).clean) rfl

theorem one_plain (strict : Bool) (source : Source .t_stat p) (empty : collectVars p = []) :
    Plain (one strict p) := by
  have clean := (one_source strict source).clean
  refine ⟨clean,?_,?_,?_⟩
  · rw [mode strict source]
    exact Branch.boolean_clean _
  · exact compute_eq r444 (single_ok clean) rfl
  · rw [compute_eq (v := ls (collectVars (one strict p))) r447 (single_ok clean) rfl,
      names,empty]
    rfl

structure Single (file : Prog) (strict : Bool) (body : T) : Prop where
  source : Source .t_prog file.val
  ready : Source .t_stat body
  annotated : (prepare file).val = one strict body
  empty : collectVars body = []

theorem Single.of_source (source : Source .t_stat p) (code : file.val = one strict p)
    (ready : Source .t_stat q) (info : annotate (flag strict) [] p = q) (empty : collectVars q = []) :
    Single file strict q := by
  refine ⟨code.symm ▸ one_source strict source,ready,?_,empty⟩
  rw [one_prepare source code,info]

theorem Single.mode (h : Single file strict p) :
    F.prog_intro_strictness_1 (prepare file) = Branch.bit strict := by
  apply Subtype.ext
  change op {} "prog_intro_strictness" [(prepare file).val] = flag strict
  rw [h.annotated]
  exact Global.mode strict h.ready

theorem Single.start (h : Single file strict p) :
    active (prepare file) = entry strict := congrArg F.execution_ctx_initial_1 h.mode

theorem Single.plain (h : Single file strict p) : Plain (prepare file).val :=
  h.annotated.symm ▸ one_plain strict h.ready h.empty

theorem Single.bindings (cfg : Input) (h : Single file strict p) :
    Execution.Derives cfg (.expr F.state_initial_0 (entry strict) (invoke (prepare file)) o)
      ↔ o = F.out_void_1 F.state_initial_0 :=
  binding_iff cfg initial_scope (entry_root strict) h.plain

theorem Single.begin_iff (cfg : Input) (h : Single file strict p) :
    Execution.Derives cfg (.javascript file o) ↔
      Execution.Derives cfg (.prog F.state_initial_0 (entry strict) (prepare file) o) := by
  have root : Root (active (prepare file)) := h.start.symm ▸ entry_root strict
  rw [launch_iff cfg h.plain root,h.start]

end JsProof.JSCert.Typed.Invariant.Script.Global

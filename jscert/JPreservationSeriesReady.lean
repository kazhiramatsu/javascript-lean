import JPreservationSeriesTail
import JPreservationGlobalSingle

/-! Map the actual add_infos_prog traversal over a list of statements.
    The declaration side condition checks every annotated statement,
    including those skipped by an earlier abrupt completion. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Series
open Concrete Total Window Control Sequence Global
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


def adjust (strict : Bool) (xs : List T) := xs.map (annotate (flag strict) [])
def NoVars (xs : List T) := ∀ p ∈ xs, collectVars p = []

structure Ready (file : Prog) (strict : Bool) (xs : List T) : Prop where
  source : Source .t_prog file.val
  annotated : (prepare file).val = top strict xs
  noVars : NoVars xs

variable {cfg : Input} {st : St} {cx : Ctx} {e : ExtProg} {out : Out} {strict : Bool}
  {xs ys : List T} {p s c v t r u q : T}
variable {file : Prog} {raw : List T}


theorem annotate_items (strict : Bool) (xs : List T) :
    (items xs).map (annotate (flag strict) []) = items (adjust strict xs) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    change annotate (flag strict) [] (element p) :: (items ps).map _ =
      element (annotate (flag strict) [] p) :: items (adjust strict ps)
    rw [ih]
    simp [element,annotate]

theorem annotation (strict : Bool) (xs : List T) :
    annotate no [] (top strict xs) = top strict (adjust strict xs) := by
  cases strict <;> simp [top,program,ls,annotate,no,yes,flag,T.beq_iff]
  · exact annotate_items false xs
  · exact annotate_items true xs

theorem vars_empty (strict : Bool) (noVars : NoVars xs) :
    collectVars (top strict xs) = [] := by
  have step : (items xs).flatMap collectVars = [] := by
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      have head := noVars a (.head _)
      have tail := ih (fun p mem => noVars p (.tail _ mem))
      change collectVars (element a) ++ (items rest).flatMap collectVars = []
      rw [tail]
      simp [element,collectVars,head]
  simp [top,program,ls,collectVars,flag,step]

theorem functions_empty (strict : Bool) (xs : List T) :
    ((top strict xs).atN 1).args.filterMap
      (fun e => if e.tag == "element_func_decl" then some (.node "funcdecl_intro" e.args) else none) =
      ([] : List T) := by
  change (items xs).filterMap _ = ([] : List T)
  induction xs with
  | nil => rfl
  | cons p ps ih => exact ih

theorem mode_raw (h : Entries xs) (strict : Bool) :
    op {} "prog_intro_strictness" [top strict xs] = flag strict :=
  compute_eq r446 (single_ok (h.syntax strict).clean) rfl

theorem Ready.of_source (source : Entries raw) (code : file.val = top strict raw)
    (info : adjust strict raw = xs) (empty : NoVars xs) : Ready file strict xs := by
  refine ⟨code.symm ▸ source.syntax strict,?_,empty⟩
  change op {} "add_infos_prog" [F.strictness_false_0.val,file.val] = _
  have initial : F.strictness_false_0.val = no := compute_eq (xs := []) r985 rfl rfl
  rw [initial,code]
  rw [compute_eq (v := annotate no [] (top strict raw)) r81
    (both_ok Catch.no_ok (source.syntax strict).clean) rfl,annotation,info]

theorem Ready.plain (h : Ready file strict xs) (ok : Entries xs) :
    Plain (prepare file).val := by
  rw [h.annotated]
  have clean := (ok.syntax strict).clean
  refine ⟨clean,?_,?_,?_⟩
  · rw [mode_raw ok strict]
    exact Branch.boolean_clean _
  · apply compute_eq r444 (single_ok clean)
    change some (ls (((top strict xs).atN 1).args.filterMap
      (fun e => if e.tag == "element_func_decl" then some (.node "funcdecl_intro" e.args) else none))) = _
    rw [functions_empty]
    rfl
  · rw [compute_eq (v := ls (collectVars (top strict xs))) r447 (single_ok clean) rfl,
      vars_empty strict h.noVars]
    rfl

theorem Ready.start (h : Ready file strict xs) (ok : Entries xs) :
    active (prepare file) = entry strict := by
  apply congrArg F.execution_ctx_initial_1
  apply Subtype.ext
  change op {} "prog_intro_strictness" [(prepare file).val] = flag strict
  rw [h.annotated,mode_raw ok strict]

theorem Ready.begin_iff (h : Ready file strict xs) (ok : Entries xs) :
    Execution.Derives cfg (.javascript file out) ↔
      Execution.Derives cfg (.prog F.state_initial_0 (entry strict) (prepare file) out) := by
  have root : Root (active (prepare file)) := (h.start ok).symm ▸ entry_root strict
  rw [launch_iff cfg (h.plain ok) root,h.start ok]

end JsProof.JSCert.Typed.Invariant.Script.Series

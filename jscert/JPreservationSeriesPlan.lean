import JPreservationSeriesBuild

/-!
One composition rule for top-level statements and for blocks. Evaluation
of a later statement sees the state delivered by its predecessor. The
prefix result determines whether to evaluate or to skip the added item.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Series
open Concrete Total Window Control Sequence
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


inductive Plan (cfg : Input) (st : St) (cx : Ctx) : List T → T → T → Prop where
  | begin : StateOK st.val → Context st.val cx.val → Plan cfg st cx [] st.val (result "normal")
  | push {xs t r p u q} : Plan cfg st cx xs t r → Last cfg t cx.val r p u q →
      Plan cfg st cx (xs ++ [p]) u q

variable {cfg : Input} {st : St} {cx : Ctx} {e : ExtProg} {out : Out} {strict : Bool}
  {xs ys : List T} {p s c v t r u q : T}


theorem Plan.entries (h : Plan cfg st cx xs t r) : Entries xs := by
  induction h with
  | begin => exact .nil
  | push _ last first => exact first.push last.source last.typed

theorem Plan.asBlock (h : Plan cfg st cx xs t r) : Block cfg st.val cx.val xs t r := by
  induction h with
  | begin state context => exact .empty _ _ _ state context
  | push _ last first => exact first.snoc last

theorem Plan.force (h : Plan cfg st cx xs t r)
    (run : Execution.Derives cfg (.prog st cx e out)) (code : e.val = top strict xs) :
    out.val = done t r := by
  induction h generalizing e out with
  | begin state _ => exact zero state run code
  | push before last ih =>
    obtain ⟨prior,finalTerm,prefixRun,final,tail⟩ := decompose before.entries run code
    have seen := ih prefixRun (before.entries.spelling strict)
    apply last_result last tail
    change op {} "prog_1" [prior.val,finalTerm.val] = _
    rw [seen,final]
    exact node_eq r442 (both_ok (Outcome.clean
        (.terminated before.asBlock.effect.final before.asBlock.effect.result))
        (elem_source last.source).clean)

theorem Plan.admits (h : Plan cfg st cx xs t r) (strict : Bool) :
    ∃ out, Execution.Derives cfg (.prog st cx (h.entries.script strict) out) := by
  induction h with
  | begin state context =>
    have same : Entries.nil.list = F.nil_0 := Subtype.ext nil_code.symm
    exact ⟨F.out_ter_2 st F.resvalue_empty_0,by
      change Execution.Derives cfg (.prog st cx (F.prog_intro_2 (Branch.bit strict) Entries.nil.list) _)
      rw [same]
      exact .red_prog_nil _ _ _⟩
  | @push xs t r p u q before last ih =>
    obtain ⟨prior,earlier⟩ := ih
    let mid : St := ⟨t,before.asBlock.effect.typed⟩
    let stmt : Stmt := ⟨p,last.typed⟩
    have value := before.force earlier (before.entries.spelling strict)
    obtain ⟨answer,proceed⟩ := enables st mid (stmt := stmt) (prior := prior) last
      before.asBlock.effect.final before.asBlock.effect.result value
    exact ⟨answer,combine (stmt := stmt) before.entries last.source earlier proceed⟩

theorem Plan.execution_iff (h : Plan cfg st cx xs t r) (code : e.val = top strict xs) :
    Execution.Derives cfg (.prog st cx e out) ↔ out.val = done t r := by
  refine ⟨fun run => h.force run code,?_⟩
  intro value
  obtain ⟨o,actual⟩ := h.admits strict
  have exactResult := h.force actual (h.entries.spelling strict)
  have same : out = o := Subtype.ext (value.trans exactResult.symm)
  have body : e = (h.entries.script strict : ExtProg) :=
    Subtype.ext (code.trans (h.entries.spelling strict).symm)
  rw [same,body]
  exact actual

theorem Plan.block_iff (h : Plan cfg st cx xs t r) (code : e.val = top strict xs) :
    Execution.Derives cfg (.prog st cx e out) ↔ Runs cfg st.val cx.val (block xs) out.val :=
  (h.execution_iff code).trans h.asBlock.effect.execution_iff.symm

theorem Plan.certified (h : Plan cfg st cx xs t r)
    (run : Execution.Derives cfg (.prog st cx e out)) (code : e.val = top strict xs) :
    Certified (.prog st cx e out) st.val cx.val t r := by
  have body := h.asBlock.effect
  have exactResult := h.force run code
  have ok : Outcome out.val := exactResult.symm ▸ Outcome.terminated body.final body.result
  have src : Code st.val .t_ext_prog e.val := code.symm ▸ Code.prog (h.entries.syntax strict)
  exact ⟨entered body.state body.context src,⟨ok.clean,ok⟩,exactResult,body.final,
    body.context.later body.frame,body.frame,body.result⟩

end JsProof.JSCert.Typed.Invariant.Script.Series

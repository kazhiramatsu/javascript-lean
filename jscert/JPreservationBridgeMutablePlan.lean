import JPreservationBridgeMutableRun

/-!
The optional bare declaration performs no assignment. The leading
literal establishes a saved slot that survives an empty loop. In both
source forms the exact program entry sequence is kept, even when the
Flow script has no separate declaration node.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}

theorem Counter.bare_effect (p : Counter)
    (state : StateOK st.val) (context : Context st.val cx.val) :
    Effect cfg st.val cx.val p.bare st.val (result "normal" emptyRV) := by
  have one := Local.uninitialized (cfg := cfg) (name := p.label) state context p.named
  have done := (Local.single_decl one).statement
  have nil : (F.nil_0 : Local.Items).val = nilV := compute_eq (xs := []) r321 rfl rfl
  rw [Local.item_cons one.syntaxOK (tail := F.nil_0) (by rw [nil]; exact .nil),
    Local.bare_eq (name := p.label) p.named,nil] at done
  exact done

theorem Counter.loop_effect (p : Counter) (bridge : Projects (Execution.Derives cfg))
    (action : ForLoop.Flip cfg st cx p.label p.enter mid post) :
    Effect cfg st.val cx.val (p.term Loop.plain) post.val (result "normal" (slot p.finish.value)) := by
  have h := action.setup.assignment
  have start : Start cfg mid cx := ⟨bridge,h.final,h.context.later h.frame⟩
  obtain ⟨src,tree⟩ := p.layout (labs := plain) Loop.plain_source
    (p.block_source start) (p.block_code start)
  have report := p.finish.regular action.final p.normal
  have effect := Local.effect (cmd := p.command plain (p.block start))
    h.state h.context (tree.symm ▸ src) (p.exact start action)
    action.final action.frame report.result report.actual
  rw [tree] at effect
  exact effect

theorem Counter.script (p : Counter) (bridge : Projects (Execution.Derives cfg))
    (action : ForLoop.Flip cfg st cx p.label p.enter mid post) :
    Series.Plan cfg st cx p.code post.val (result "normal" (scalar p.old)) := by
  have loop := p.loop_effect bridge action
  have leading := Series.literal_normal (st := st) (cx := cx) bridge p.prior.literal
    loop.state loop.context
  have before : Series.Plan cfg st cx ((if p.inside then [] else [p.bare]) ++
      [Series.evaluate p.prior.term]) st.val (result "normal" (scalar p.prior.value)) := by
    split
    · exact .first leading
    · have head := Series.Plan.first (st := st) (cx := cx)
        (p.bare_effect (cfg := cfg) loop.state loop.context)
      have prior := head.next (.inl rfl) leading
      rw [Sequence.empty_fill leading.result] at prior
      exact prior
  have plan := before.next (saved [p.prior] _) loop
  have filled : Sequence.fill (scalar p.prior.value) (result "normal" (slot p.finish.value)) =
      result "normal" (scalar p.old) := by
    unfold old
    cases p.finish.value <;> rfl
  rw [filled,List.append_assoc] at plan
  exact plan

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable

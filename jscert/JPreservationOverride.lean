import JPreservationCompose
import JPreservationComplete
import JTryReview

/-!
Concrete regression for the ambiguity exhibited by ReferenceTry.overlap.
A projection is supplied by execution_projects after dispatch is built.
-/
namespace JsProof.JSCert.Typed.Invariant.Control
open Concrete Total Window
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {cfg : Input} {s : St} {c : Ctx} {p : Stmt} {t r : T}

theorem segment (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK s.val) (hc : Context s.val c.val) (src : Source .t_stat p.val)
    (pred : Segment s.val c.val .t_ext_stat p.val t r) (typed : Has .t_state t) :
    Effect cfg s.val c.val p.val t r := by
  obtain ⟨ht,frame,result⟩ := pred.post hs hc
  have complete (o : Out) :
      Execution.Derives cfg (.stat s c p o) ↔ o.val = done t r :=
    pred.characterize hs hc typed (j := .stat s c p o) rfl bridge
  refine ⟨hs,hc,src,p.property,ht,typed,frame,result,?_,?_⟩
  · let out := terminal ⟨t,typed⟩ r ht result
    exact run ((complete out).mpr rfl)
  · intro out execution
    obtain ⟨got,read,d⟩ := Runs.project (s := s) (c := c) (e := p) execution
    exact read.symm.trans ((complete got).mp d)

theorem Effect.iff_derives (effect : Effect cfg s.val c.val p.val t r) (o : Out) :
    Execution.Derives cfg (.stat s c p o) ↔ o.val = done t r := by
  constructor
  · exact fun h => effect.force (run h)
  · intro out
    exact Runs.typed ((effect.execution_iff (o := o.val)).mpr out)

theorem bool_throw (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK s.val) (hc : Context s.val c.val) (b : Bool) :
    Effect cfg s.val c.val (ReferenceTry.statement b).val s.val (result "throw" (flag b)) := by
  have raw : (ReferenceTry.statement b).val =
      .node "stat_throw" [.node "expr_literal" [.node "literal_bool" [flag b]]] := by
    change op {} "stat_throw" [op {} "expr_literal" [.node "literal_bool" [flag b]]] = _
    rw [node_eq r256 (single_ok (Source.clean (.boolLiteral b)))]
    exact node_eq r960 (single_ok (Atom.source
      (Atom.literal (c := c.val) (Literal.boolean b))).clean)
  apply segment (p := ReferenceTry.statement b) bridge hs hc _ _ s.property
  · rw [raw]
    exact .node rfl (.group30 .stat_throw_1) r960
      (.args (Atom.source (Atom.literal (c := c.val) (Literal.boolean b))) .noArgs)
  · rw [raw]
    exact .throwExpr (.literal (.boolean b))

theorem overriding (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK s.val) (hc : Context s.val c.val) :
    Effect cfg s.val c.val ReferenceTry.program.val s.val (result "throw" no) := by
  have one := bool_throw bridge hs hc true
  have two := bool_throw bridge hs hc false
  have code : ReferenceTry.program.val = protect (ReferenceTry.statement true).val
      (ReferenceTry.statement false).val :=
    protect_code _ _ one.source two.source
  rw [code]
  exact one.protect two

theorem overrides_only (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK s.val) (hc : Context s.val c.val) (o : Out) :
    Execution.Derives cfg (.stat s c ReferenceTry.program o) ↔ o = ReferenceTry.out s false := by
  have eff := overriding bridge hs hc
  rw [Effect.iff_derives (p := ReferenceTry.program) (s := s) (c := c) eff o]
  constructor
  · intro eq
    exact Subtype.ext (eq.trans (ReferenceTry.rawOut s hs.clean false).symm)
  · rintro rfl
    exact ReferenceTry.rawOut s hs.clean false

theorem strict_repair (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK s.val) (hc : Context s.val c.val) :
    Derives cfg (.stat s c ReferenceTry.program (ReferenceTry.out s true)) ∧
    ¬ Execution.Derives cfg (.stat s c ReferenceTry.program (ReferenceTry.out s true)) ∧
    Execution.Derives cfg (.stat s c ReferenceTry.program (ReferenceTry.out s false)) := by
  obtain ⟨old,_,different⟩ := ReferenceTry.overlap cfg s c hs.clean
  exact ⟨old,fun run => different (congrArg Subtype.val
    ((overrides_only bridge hs hc _).mp run)),(overrides_only bridge hs hc _).mpr rfl⟩

end JsProof.JSCert.Typed.Invariant.Control

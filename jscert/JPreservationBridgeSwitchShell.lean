import JPreservationBridgeSwitch

/-!
A direct switch admits no continue, including in unselected arms.
A do-while(false) wrapper provides the target for an unlabelled
continue. The wrapper's test runs after every completed switch.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Cases
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)

open JsProof.Test262.Completions (Completion Exit Event returned)
open JsProof.Test262.Completions.Flow (driver)
open Series (Plan)
variable {cfg : Input} {st : St} {cx : Ctx}
open Posted (Jump)
open Statements (Component Grammar Law Linked)
open Switch (Exact)
open JsProof.Test262.Completions.Flow (evaluation_grows)

def Layout.eligible (p : Layout) (w : Bool) : Prop :=
  w = true ∨ (p.legacy.mode ≠ .more ∧ (selected p.modern).mode ≠ .more ∧
    p.branches.all (fun x => decide (x.2.line.mode ≠ .more)) = true)

instance (p : Layout) (w : Bool) : Decidable (p.eligible w) := by
  unfold Layout.eligible
  infer_instance

def Layout.wrapped (p : Layout) (labs : T) :=
  PostLoop.loop labs (Branch.literal false).val (Sequence.block [p.term labs])

def Layout.inLoop (p : Layout) := Statement.once [] (.block [p.statement])

def Layout.component (p : Layout) (w : Bool) : Component where
  spelling := if w then [.word "do",.lc] ++ p.words ++ [.rc,.word "while",.lp,.word "false",.rp]
    else p.words
  trailingSemi := w
  statement := if w then p.inLoop else p.statement
  raw := if w then p.wrapped nilV else p.term nilV
  code := if w then p.wrapped Loop.plain else p.term Loop.plain
  old := p.legacy.value
  modern := (selected p.modern).value.getD .undef
  log := if w then log p.modern ++ [.test false] else log p.modern

variable {p : Layout} {w : Bool}

theorem Valid.raw_loop (v : Valid cfg p) :
    Source .t_stat (p.wrapped nilV) ∧ Has .t_stat (p.wrapped nilV) := by
  have source : Source (.seq .t_stat) (ls [p.term nilV]) := .cons v.raw.1 .nil
  have list : Has (.seq .t_stat) (ls [p.term nilV]) :=
    has_op (.group6 .sym47) (.cons v.raw.2 (.cons (@F.nil_0 .t_stat).property .nil))
      (Sequence.singleton_list v.raw.1.clean)
  have block : Has .t_stat (Sequence.block [p.term nilV]) :=
    has_op (.group28 .stat_block_1) (.cons list .nil) (node_eq r904 (single_ok source.clean))
  have start := Comparison.raw_loop false (Sequence.block_source source) block
  exact ⟨PostLoop.source start,PostLoop.typed start⟩

theorem Valid.loop_info (v : Valid cfg p) (strict : Bool) :
    annotate (flag strict) [] (p.wrapped nilV) = p.wrapped Loop.plain ∧
      collectVars (p.wrapped Loop.plain) = [] := by
  obtain ⟨same,none⟩ := v.info strict
  unfold flag at same
  generalize raw : p.term nilV = x at same
  generalize tagged : p.term Loop.plain = y at same none
  unfold Layout.wrapped
  rw [raw,tagged]
  simp [PostLoop.loop,Global.literal_shape,Sequence.block,Loop.plain,nilV,ls,
    emptyLab,atom,annotate,collectVars,same,none,flag]

theorem Mark.resume (m : Mark) :
    Loop.mode Loop.plain m.finish.result = .again := by
  obtain ⟨k,val,_⟩ := m
  cases k <;> rfl

theorem Mark.finished_value (m : Mark) (safe : m.mode ≠ .more) :
    m.finish.result = Concrete.result "normal" (slot m.value) := by
  obtain ⟨k,val,_⟩ := m
  cases k <;> first | rfl | exact False.elim (safe rfl)

theorem Valid.legacy (v : Valid cfg p) (safe : p.eligible w) (h : Start cfg st cx) :
    Effect cfg st.val cx.val (p.component w).code st.val (result "normal" (slot p.legacy.value)) := by
  have sw := v.effect h
  cases w with
  | false =>
    rw [p.legacy.finished_value (safe.resolve_left (by decide)).1] at sw
    exact sw
  | true =>
    have body := (Sequence.singleton_block sw).effect
    have test := Branch.literal_test (s := st) (c := cx) h.bridge h.state h.context false
    have ready := Loop.literal_ready test body.source body.statement
    have endStep := PostLoop.once ready body p.legacy.resume test
    rw [← Posted.remember p.legacy.finish.mode.exit p.legacy.value]
    exact endStep

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Cases

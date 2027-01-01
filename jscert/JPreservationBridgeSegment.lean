import JPreservationBridgeSelector

/-!
A case statement list permits a sequence of literal statements and
an optional final transfer, with or without an extra pair of braces.
The additional block is a real statement in each AST.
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

structure Line where
  front : Arm
  mode : Mode

def Mode.tokens : Mode → List Lexeme
  | .ordinary => []
  | .stop => [.word "break",.semi]
  | .more => [.word "continue",.semi]

def Mode.terms : Mode → List T
  | .ordinary => []
  | .stop => [Jump.stop.term]
  | .more => [Jump.more.term]

def Mode.items : Mode → List Statement
  | .ordinary => []
  | .stop => [.jump Jump.stop.kind]
  | .more => [.jump Jump.more.kind]

def Line.mark (x : Line) := keep x.front x.mode
def Line.terms (x : Line) := Comparison.terms x.front ++ x.mode.terms
def Line.items (x : Line) := values x.front ++ x.mode.items
def Line.words (x : Line) := Comparison.words x.front ++ x.mode.tokens

theorem branch_plan (j : Jump) (xs : Arm) (h : Start cfg st cx) :
    Plan cfg st cx (terms xs ++ [j.term]) st.val (encode ⟨j.kind,output xs⟩) := by
  have head := arm_plan (st := st) (cx := cx) h.bridge h.state h.context xs
  have step := head.next (saved xs _) (j.effect (st := st) (cx := cx) h.bridge h.state h.context)
  rw [Posted.fill_result] at step
  exact step

theorem Line.plan (x : Line) (h : Start cfg st cx) :
    Plan cfg st cx x.terms st.val x.mark.result := by
  obtain ⟨xs,k⟩ := x
  cases k with
  | ordinary =>
    simp only [terms,Mode.terms,List.append_nil]
    exact arm_plan (st := st) (cx := cx) h.bridge h.state h.context xs
  | stop => exact branch_plan .stop xs h
  | more => exact branch_plan .more xs h

theorem Line.info (x : Line) (strict : Bool) :
    Posted.Prepared strict (ls x.terms) := by
  have front := terms_info x.front strict
  have tail : (x.mode.terms.map (annotate (flag strict) [])) = x.mode.terms ∧
      x.mode.terms.flatMap collectVars = [] := by
    cases x.mode <;> simp [Mode.terms,(Jump.info Jump.stop strict).1,(Jump.info Jump.stop strict).2,
      (Jump.info Jump.more strict).1,(Jump.info Jump.more strict).2]
  simp [Posted.Prepared,ls,terms,annotate,collectVars,front.1,front.2,tail.1,tail.2]

theorem Line.runs (x : Line) (s : Completions.State) :
    evaluate 1 2 (.block x.items) s = some (x.mark.completion,s) := by
  obtain ⟨xs,k⟩ := x
  cases k with
  | ordinary =>
    simp only [items,Mode.items,List.append_nil]
    exact (block_list xs s).replay
  | stop => exact Jump.stop.runs xs s
  | more => exact Jump.more.runs xs s

structure Segment where
  line : Line
  wrapped : Bool

def Segment.mark (a : Segment) := a.line.mark

def Segment.terms (a : Segment) :=
  if a.wrapped then [Sequence.block a.line.terms] else a.line.terms

def Segment.items (a : Segment) :=
  if a.wrapped then [Statement.block a.line.items] else a.line.items

def Segment.words (a : Segment) :=
  if a.wrapped then [.lc] ++ a.line.words ++ [.rc] else a.line.words

theorem Segment.block (a : Segment) (h : Start cfg st cx) :
    Sequence.Block cfg st.val cx.val a.terms st.val a.mark.result := by
  have plan := (a.line.plan h).asBlock
  rw [terms]
  split
  · exact Sequence.singleton_block plan.effect
  · exact plan

theorem Segment.info (a : Segment) (strict : Bool) :
    Posted.Prepared strict (ls a.terms) := by
  obtain ⟨same,no⟩ := a.line.info strict
  rw [terms]
  split
  · change Posted.Prepared strict (.node "list" [Sequence.block a.line.terms])
    simp [Posted.Prepared,Sequence.block,annotate,collectVars,same,no]
  · exact ⟨same,no⟩

theorem Segment.runs (a : Segment) (s : Completions.State) :
    evaluate 1 3 (.block a.items) s = some (a.mark.completion,s) := by
  have run := a.line.runs s
  rw [items]
  split
  · have one : Listed (evaluate 1 2) [Statement.block a.line.items] s a.mark.completion s := by
      by_cases normal : a.mark.completion.kind = .normal
      · rw [← Completions.append_empty a.mark.completion]
        exact .step run normal .done
      · exact .exit run normal
    exact one.replay
  · exact evaluation_grows (by decide : 2 ≤ 3) (Nat.le_refl 1) _ _ _ _ run

def Segment.body (a : Segment) (h : Start cfg st cx) : Switch.Body :=
  ⟨ls a.terms,(a.block h).typed⟩

theorem Segment.clean (a : Segment) (h : Start cfg st cx) :
    (a.body h).val.ok = true := (a.block h).syntaxOK.clean

theorem Segment.exact (a : Segment) (h : Start cfg st cx) :
    Exact cfg st cx (F.stat_block_1 (a.body h)) (a.mark.out st h.state) :=
  Switch.block_exact (a.block h) rfl rfl

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Cases

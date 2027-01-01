import JPreservationBridgeSegment

/-!
An ordered case list. The selected suffix starts at the *first*
matching selector. Repeated keys are allowed. A default clause is
represented separately by a missing selector in the modern list.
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

structure Row where
  key : Selector
  body : Segment

abbrev Rows := List Row
abbrev Path := List (Option Scalar × Segment)

def Row.term (r : Row) : T :=
  .node "switchclause_intro" [r.key.code.val,ls r.body.terms]

def Row.words (r : Row) :=
  [Lexeme.word "case",r.key.val.token,.colon] ++ r.body.words

def pack (xs : Rows) := ls (xs.map Row.term)
def spelled (xs : Rows) := xs.flatMap Row.words

def trail (xs : Rows) : Path :=
  xs.map fun x => (some x.key.value,x.body)

def clauses (xs : Path) :=
  xs.map fun x => (x.1,Statement.block x.2.items)

def pick (v : Selector) : Rows → Rows
  | [] => []
  | x :: xs => if x.key.value = v.value then x :: xs else pick v xs

def selected : Path → Mark
  | [] => blank
  | x :: xs => x.2.mark.next (selected xs)

def log : Path → List Event
  | [] => []
  | x :: xs => .branch x.1 :: (if x.2.mark.mode = .ordinary then log xs else [])

theorem Row.info (x : Row) (strict : Bool) : Posted.Prepared strict x.term := by
  obtain ⟨a,b⟩ := x.key.info strict
  obtain ⟨c,d⟩ := x.body.info strict
  simp [Posted.Prepared,term,annotate,collectVars,a,b,c,d]

theorem pack_info (xs : Rows) (strict : Bool) : Posted.Prepared strict (pack xs) := by
  have rest : (xs.map Row.term).map (annotate (flag strict) []) = xs.map Row.term ∧
      (xs.map Row.term).flatMap collectVars = [] := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih =>
      obtain ⟨a,b⟩ := x.info strict
      simp only [List.map_cons,List.flatMap_cons,a,b,ih.1,ih.2,List.nil_append,and_self]
  unfold pack ls
  constructor
  · rw [annotate]
    exact congrArg (T.node "list") rest.1
  · rw [collectVars] <;> first | exact rest.2 | simp

theorem Row.source (r : Row) (h : Start cfg st cx) : Source .t_switchclause r.term :=
  .node rfl (.group31 .switchclause_intro_2) r992
    (.args r.key.source (.args (r.body.block h).syntaxOK .noArgs))

theorem table_source (xs : Rows) (h : Start cfg st cx) :
    Source (.seq .t_switchclause) (pack xs) := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact .cons (x.source h) ih

def table (h : Start cfg st cx) : Rows → Switch.Rows
  | [] => F.nil_0
  | x :: xs => Switch.cons x.key.code (x.body.body h) (table h xs)

theorem table_code (h : Start cfg st cx) (xs : Rows) : (table h xs).val = pack xs := by
  induction xs with
  | nil => exact Switch.nil_rows
  | cons x xs ih =>
    have ok : (table h xs).val.ok = true := ih.symm ▸ (table_source xs h).clean
    have data := Switch.cons_data (e := x.key.code) (a := x.body.body h) (q := table h xs)
      (Switch.row_clean x.key.source.clean (x.body.clean h) ok)
    rw [table,data.1,ih]
    rfl

theorem table_clean (h : Start cfg st cx) (xs : Rows) : (table h xs).val.ok = true :=
  (table_code h xs).symm ▸ (table_source xs h).clean

theorem choose (v : Selector) (xs : Rows) :
    Completions.Flow.chooseCases v.value (clauses (trail xs)) =
      clauses (trail (pick v xs)) := by
  have miss : Completions.Flow.fromKey (α := Statement) none (clauses (trail xs)) = [] := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change Completions.Flow.fromKey none ((some x.key.value,_) :: clauses (trail xs)) = []
      rw [Completions.Flow.fromKey,ite_eq_right (by simp)]
      exact ih
  have hit : Completions.Flow.fromKey (some v.value) (clauses (trail xs)) =
      clauses (trail (pick v xs)) := by
    clear miss
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change Completions.Flow.fromKey _ ((some x.key.value,_) :: clauses (trail xs)) = _
      rw [Completions.Flow.fromKey,pick]
      by_cases eq : x.key.value = v.value
      · rw [ite_eq_left (congrArg some eq),ite_eq_left eq]
        rfl
      · rw [ite_eq_right (fun h => eq (Option.some.inj h)),ite_eq_right eq]
        exact ih
  rw [Completions.Flow.chooseCases,hit,miss]
  cases clauses (trail (pick v xs)) <;> rfl

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Cases

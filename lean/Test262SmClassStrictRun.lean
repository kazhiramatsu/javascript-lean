import Test262SmClassStrictPrevent

/-!
Class strictness applies throughout the constructor, computed name and heritage expression. Reaching a computed name needs the class pair. A failing heritage expression prevents creating that pair. Only constructor bodies enter via base construction. All caught TypeErrors retain preceding allocations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassStrict
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held)

open SmClassPrototype (same endCheck verify verify_iff)

open SmSuperAccess (hooks constant)
open SmSuperAbsent (Caught caught after)


def Attempt.title (a : Attempt) :=
  match a.site with
  | .ctor => if a.expression then "aExpr" else "a"
  | _ => "b"

def Attempt.pair (a : Attempt) (h : Store) :=
  TargetSuper.fresh TargetSuper.origin a.title 0 h

def Attempt.thisObject (h : Store) := FunctionNew.Base.fresh 0 (.object h.nodes.length)

def Attempt.entry (a : Attempt) (h : Store) :=
  match a.site with
  | .ctor => ((a.pair h).allocate (Attempt.thisObject h)).2
  | .methodName => a.pair h
  | .heritage => h

def Attempt.output (a : Attempt) (h : Store) :=
  if a.argument then locked (a.entry h) else a.entry h

def Attempt.body (a : Attempt) : FunctionNew.Base.Body Unit :=
  fun _ h => Assignment.run (assignment true a.argument (num a.literal)) h

def Attempt.run (a : Attempt) (h : Store) :=
  match a.site with
  | .ctor => FunctionNew.Base.construct deny a.body 0 (h.nodes.length+1) 1 (a.pair h)
  | .methodName => a.body 0 (a.pair h)
  | .heritage => a.body 0 h

theorem Attempt.fresh {h} (ok : Ready h) (a : Attempt) : Ready (a.pair h) :=
  ok.kept (TargetSuper.materialized _ _ _ _).2.2.2.2

theorem Attempt.ready {h} (ok : Ready h) (a : Attempt) : Ready (a.entry h) := by
  rcases a with ⟨s,e,u,v⟩
  cases s with
  | ctor => exact (Attempt.fresh ok _).fresh _
  | methodName => exact Attempt.fresh ok _
  | heritage => exact ok

theorem Attempt.ready_output {h} (ok : Ready h) (a : Attempt) : Ready (a.output h) := by
  unfold output
  split
  · exact (a.ready ok).kept (locked_preserves _)
  · exact a.ready ok

theorem Attempt.denied {h} (ok : Ready h) (a : Attempt) :
    Assignment.Executes (assignment true a.argument (num a.literal)) (a.entry h)
      (.typeError,a.output h) := by
  unfold output
  cases a.argument
  · exact missing_write (a.ready ok) true _
  · exact strict_write (a.ready ok) _

def Attempt.Creation (a : Attempt) (h : Store) :=
  FunctionNew.Base.Constructed deny a.body 0 (h.nodes.length+1) 1 (a.pair h) (.typeError,a.output h)

theorem Attempt.constructed {h} (ok : Ready h) (a : Attempt) (ctor : a.site = .ctor) :
    a.Creation h := by
  have read : Get deny (a.pair h) (h.nodes.length+1) (key "prototype") (.object (h.nodes.length+1))
      1 (.normal (.object h.nodes.length),a.pair h) :=
    ⟨_,.own (TargetSuper.materialized TargetSuper.origin a.title 0 h).2.2.2.1 rfl,.data⟩
  have body : a.body (a.pair h).nodes.length (a.entry h) = some (.typeError,a.output h) :=
    Assignment.run_iff.mpr (a.denied ok)
  unfold entry at body
  rw [ctor] at body
  exact FunctionNew.Base.Constructed.entered (out:=(.typeError,a.output h)) read rfl body

theorem Attempt.fails {h} (ok : Ready h) (a : Attempt) :
    a.run h = some (.typeError,a.output h) := by
  have body := Assignment.run_iff.mpr (a.denied ok)
  unfold run
  cases site : a.site with
  | ctor => exact FunctionNew.Base.construct_iff.mpr (a.constructed ok site)
  | methodName | heritage => unfold entry at body; rw [site] at body; exact body

structure Failed (a : Attempt) (h : Store) : Prop where
  entered : a.site = .ctor → a.Creation h
  denied : Assignment.Executes (assignment true a.argument (num a.literal)) (a.entry h)
    (.typeError,a.output h)
  comparison : Assignment.Executes (assignment false a.argument (num a.literal)) (a.entry h)
      (if a.argument then .normal (num a.literal) else .typeError,a.output h)
  completion : a.run h = some (.typeError,a.output h)
  handled : Caught true (a.output h)

theorem failed {h} (ok : Ready h) (a : Attempt) : Failed a h := by
  refine ⟨a.constructed ok,a.denied ok,?_,a.fails ok,caught _ (a.ready_output ok).error⟩
  unfold Attempt.output
  cases a.argument
  · exact missing_write (a.ready ok) false _
  · exact sloppy_write (a.ready ok) _

def execute : List Attempt → Store → Option Store
  | [],h => some h
  | a::as,h => do
    let (.typeError,t) ← a.run h | none
    execute as (after t)

inductive Trace : List Attempt → Store → Store → Prop
  | nil : Trace [] h h
  | cons : Failed a h → Trace as (after (a.output h)) t → Trace (a::as) h t

theorem Trace.done {xs h t} (ok : Trace xs h t) : execute xs h = some t := by
  induction ok with
  | nil => rfl
  | cons step _ ih => exact repack step.completion ih

theorem total (xs : List Attempt) {h} (ok : Ready h) :
    ∃ t, Trace xs h t ∧ Ready t := by
  induction xs generalizing h with
  | nil => exact ⟨_,.nil,ok⟩
  | cons a as ih =>
    obtain ⟨t,rest,last⟩ := ih ((a.ready_output ok).fresh SmSuperAbsent.issue)
    exact ⟨t,.cons (failed ok a) rest,last⟩

theorem execute_iff {xs h t} (ok : Ready h) : execute xs h = some t ↔ Trace xs h t := by
  constructor
  · intro hit
    obtain ⟨u,steps,_⟩ := total xs ok
    cases Option.some.inj (steps.done.symm.trans hit)
    exact steps
  · exact Trace.done

end JsProof.Test262.SmClassStrict

import Test262StringIteratorRealm
import Test262StringExpressionRun

/-! Calling next on the live String generator. A successful comparison
requires both own property reads in source order, on the newly allocated
result. The generator keeps its identity across calls. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringIteration
open Objects
open Strings.Iteration
open Strings.Composition (Term Env Evaluates)
open Values (Datum)
open StringScripts (World getter)

structure Observation where
  value : Option Term
  done : Bool
  deriving Lean.ToExpr

def expected (env : Env) : Option Term → Option Datum
  | none => some .undef
  | some term => Datum.text <$> term.eval env

inductive Expected (env : Env) : Option Term → Datum → Prop where
  | undef : Expected env none .undef
  | text : Evaluates env term s → Expected env (some term) (.text s)

theorem expected_value (ok : expected env expr = some d) : Expected env expr d := by
  cases expr with
  | none => cases ok;exact .undef
  | some term =>
    obtain ⟨_,read,rfl⟩ := Assign.map_some ok
    exact .text (Strings.Composition.evaluates_iff.mp read)

def observed (r : Reply) : Datum := (r.value.map Datum.text).getD .undef

def result (h : World) (r : Reply) :=
  IteratorResult.create h 0 (.primitive (observed r)) r.value.isNone

def next (f : Frame) (h : World) (r : Reply) : Frame :=
  ⟨f.id,r.after,(result h r).2⟩

def step (env : Env) (f : Frame) (x : Observation) : Option Frame := do
  let h ← StringTrim.locate advance f.heap (.object f.id)
  let r := resume f.cursor
  let want ← expected env x.value
  if Harness.same (observed r) want && Harness.same (.flag r.value.isNone) (.flag x.done)
    then return next f h r else none

structure Returned (h : World) (r : Reply) (i : ObjectId) (t : World) : Prop where
  constructed : IteratorResult.Created h 0 (.primitive (observed r)) r.value.isNone i t
  value : Get getter t i IteratorResult.valueKey (.object i) 1
      (.normal (.primitive (observed r)),t)
  done : Get getter t i IteratorResult.doneKey (.object i) 1
      (.normal (.primitive (.flag r.value.isNone)),t)

theorem returned (h : World) (r : Reply) : Returned h r (result h r).1 (result h r).2 :=
  let c := IteratorResult.created h 0 (.primitive (observed r)) r.value.isNone
  ⟨c,(c.reads getter).1,(c.reads getter).2⟩

inductive Step (env : Env) (f : Frame) (x : Observation) : Frame → Prop where
  | call : StringMethodLoan.Resolved advance f.heap (.object f.id) h →
      IteratorObjects.accepts f.id (.object f.id) = true →
      Advances f.cursor r → Returned h r (result h r).1 (result h r).2 →
      Expected env x.value want → Harness.same (observed r) want = true →
      Harness.same (.flag r.value.isNone) (.flag x.done) = true →
      Step env f x (next f h r)

theorem stepped (ok : step env f x = some t) : Step env f x t := by
  obtain ⟨h,found,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨d,want,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next yes =>
    cases rest
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp yes
    exact .call (StringTrim.located found) (IteratorObjects.accepts_iff.mpr rfl)
      (advances _) (returned _ _) (expected_value want) a b
  next => cases rest

theorem Step.same_receiver (ok : Step env f x t) : t.id = f.id := by
  cases ok;rfl

theorem Step.finished (ok : Step env f x t) (done : f.cursor = .completed) :
    t.cursor = .completed := by
  cases ok with
  | call _ _ move =>
    rw [done] at move
    cases move
    rfl

end JsProof.Test262.StringIteration

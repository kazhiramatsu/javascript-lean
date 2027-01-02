import Test262DateGetter
import FlowPlan

/-!
Recover expression, declaration, clock and clipping computations from
the semantic witnesses. Date getters can then run their source operands
without accepting guessed epoch arguments from the caller.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.ClockRead
open Test262 Test262.DateGetter
open Objects Objects.Dates
open DateRealm (Live Holds Created Resolved)
open GeneratorMeta (V key ascii unpack repack)
open Flow (Plan Runs System)
variable {S : Type} {r : DateRealm.Realm} {m base : Method} {i : ObjectId}
  {w t u : World S} {e out : Epoch} {clock : Clock} {env : DateExpr.Env}
  {k : Nat} {now : Int} {q : DateGetter.Row} {xs ys rows : List DateGetter.Row}

open DateExpr (Expr Op Ref Env Decl)

theorem steps {a n : Int} {ops : List (DateExpr.Op × Ref)} (ran : DateExpr.Steps env a ops n) :
    DateExpr.run env a ops = some n := by
  induction ran with
  | done => rfl
  | step read safe _ more =>
    rw [DateExpr.run]
    exact repack read (repack (x := ()) (by rw [safe];rfl) more)

theorem value {x : DateExpr.Expr} {n : Int} (ev : DateExpr.Evaluated env x n) :
    x.eval env = some n := by
  obtain ⟨a,first,later⟩ := ev
  exact repack first (steps later)

theorem declarations {ds : List DateExpr.Decl} {start : Env} :
    DateExpr.declare start ds = some env ↔ DateExpr.Declared start ds env := by
  refine ⟨DateExpr.declared,?_⟩
  intro ran
  induction ran with
  | done => rfl
  | cons name fresh ev _ rest =>
    rw [DateExpr.declare]
    exact repack (x := ()) (by rw [name,fresh];rfl) (repack (value ev) rest)

theorem input {arg : DateGetter.Argument} {x : Dates.Input} :
    arg.eval env now = some x ↔ Arguments env now arg x := by
  refine ⟨DateGetter.arguments,?_⟩
  intro ok
  cases ok with
  | millis ev => rw [Argument.eval,value ev]; rfl
  | _ => rfl

theorem construct_iff {x : Dates.Input} :
    x.eval = some e ↔ Construct x e := by
  refine ⟨fun ok => (construct ok).1,?_⟩
  intro ok
  cases ok with
  | invalid => rfl
  | millis safe => rw [Dates.Input.eval,ite_eq_left safe]
  | fields eq valid day n =>
    cases eq
    rw [Dates.Input.eval,Parts.make]
    dsimp only
    rw [valid,day,n]
    rfl

theorem matches_iff {want : Expect} :
    want.matches out = true ↔ Matches out want := by
  refine ⟨matched,?_⟩
  intro ok
  cases ok <;> rw [Expect.matches,decide_eq_true rfl]

end JsProof.JSCert.Registered.ClockRead

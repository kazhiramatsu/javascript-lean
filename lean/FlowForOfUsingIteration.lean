import FlowForOfUsingDispose
import Test262ForOfUsingPost

/-!
A visit combines three cooperating machines. Their stores are local
to the iteration except for the lexical memory. A following iteration
can start only after the current stack and its reaction queue drain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfUsingComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ForOf.Lexical (Address Closure Memory Environment Answer Table)
open ForOf.Using (Hint Record AwaitState Visit value record method success)
variable {k : Hint} {env : Environment} {s t : Memory} {x n : Nat}
  {f : Closure} {stack rest : List Record} {jobs : List (Async.Job Nat)}

variable {xs ys : List Nat} {fs : List Closure} {seen : List Visit}

def Installed (kind : Hint) (old : Environment) (h : Memory) (i : Nat) (a : List Record)
    (u : Memory) (fn : Closure) : Prop :=
  Trace (register kind i (ForOf.Using.node kind i)) [] () a ∧
  Trace (ForOfScopeComposition.capture old true (value i)) h fn u

theorem installed_iff : Installed k env s x stack t f ↔
    ForOf.Using.Enter k env s x stack t f := by
  rw [Installed,register_iff,ForOf.Using.added,Option.some.injEq,ForOf.Using.enter_iff,
    Trace,trace_iff]
  change [record k x] = stack ∧ some (ForOf.Using.functionOf env s,s.bind true (value x)) =
    some (f,t) ↔ _
  rw [Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl,rfl⟩;exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩;exact ⟨rfl,rfl,rfl⟩

def savedAddress (fn : Closure) : Query.Op Address :=
  (LexicalInitComposition.resolve (none::fn.env)).bind fun addr => fetch addr .done

theorem saved_iff {a : Address} : Trace (savedAddress f) () a () ↔
    AsyncNamedScope.get (none::f.env) = some a := by
  rw [Trace,Query.trace,savedAddress,Query.bind,Query.eval,LexicalInitComposition.resolve_eq]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [Query.read]

inductive Iterations (kind : Hint) (old : Environment) :
    Memory → List Nat → Memory → List Closure → List Visit → Prop
  | done {h} : Iterations kind old h [] h [] []
  | next {h i a u fn addr work tail z closures visits} :
      Installed kind old h i a u fn →
      Trace (savedAddress fn) () addr () →
      Disposed kind i h.locals.length a work [] →
      Iterations kind old u tail z closures visits →
      Iterations kind old h (i::tail) z (fn::closures)
        (⟨h.locals.length,i,addr,work⟩::visits)

theorem iterations_iff : Iterations k env s xs t fs seen ↔
    ForOf.Using.History k env s xs t fs seen := by
  constructor
  · intro runs
    induction runs with
    | done => exact .done
    | next add addr dispose _ ih =>
      exact .step (installed_iff.mp add) (saved_iff.mp addr) (disposed_iff.mp dispose) ih
  · intro runs
    induction runs with
    | done => exact .done
    | step add addr dispose _ ih =>
      exact .next (installed_iff.mpr add) (saved_iff.mpr addr) (disposed_iff.mpr dispose) ih

theorem iterations_append : Iterations k env s (xs ++ ys) t fs seen ↔
    ∃ u ff gg aa bb, Iterations k env s xs u ff aa ∧ Iterations k env u ys t gg bb ∧
      fs = ff ++ gg ∧ seen = aa ++ bb := by
  constructor
  · intro run
    induction xs generalizing s fs seen with
    | nil => exact ⟨s,[],fs,[],seen,.done,run,rfl,rfl⟩
    | cons i tail ih =>
      rw [List.cons_append] at run
      cases run with
      | next add addr dispose rest =>
        obtain ⟨u,ff,gg,aa,bb,first,last,rfl,rfl⟩ := ih rest
        exact ⟨u,_,gg,_,bb,.next add addr dispose first,last,rfl,rfl⟩
  · rintro ⟨u,ff,gg,aa,bb,first,last,rfl,rfl⟩
    induction first with
    | done => exact last
    | next add addr dispose _ ih => exact .next add addr dispose (ih last)

theorem iterations_exact (kind old h items) :
    Iterations kind old h items (ForOf.Lexical.collect old true h (items.map value)).1
      (ForOf.Lexical.collect old true h (items.map value)).2
      (ForOf.Using.events kind h.locals.length items) :=
  iterations_iff.mpr (ForOf.Using.exact_history ..)

end JsProof.Test262.ForOfUsingComposition

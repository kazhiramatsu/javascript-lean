import FlowForOfTypedEngine
import Test262ForOfTypedRead

/-!
The admitted numeric fragment checks round-trip conversion on each
initializer and on the optional edit. The execution returns a completion
and all observations even for a wrong answer. The observer then inspects
exhaustion, the remaining expected cells and the final counter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfTypedComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ForOf (Pull Scalar Exit Final)
open ForOf.Typed (Edit cell datum supported allowed)
open ForOfComposition (Actions Models)
variable {p : Program} {s t : World} {e : Option Edit} {r : Final World}
open ByteConversions (Field)
open ForOfComposition (execute execute_eq)

def admitted (f : Field) (x : Nat) : Query.Op Unit :=
  insist (decide (x < 128)) (insist (ByteConversions.row f (datum x) (datum x)) (.done ()))

theorem admitted_iff (f : Field) (x : Nat) :
    Query.eval (admitted f x) = some () ↔ supported f x = true := by
  rw [admitted,Query.require_iff,Query.require_iff,supported,Bool.and_eq_true]
  exact and_congr Iff.rfl ⟨And.left,fun ok => ⟨ok,rfl⟩⟩

def setup (p : Program) : Query.Op Unit :=
  (Flow.Series.compile (admitted p.field) p.values).bind fun _ =>
    match p.edit with
    | none => .done ()
    | some w => insist (decide (w.index < p.values.length)) (admitted p.field w.value)

theorem setup_iff (p : Program) :
    Query.eval (setup p) = some () ↔ p.safe = true := by
  rw [setup,Query.then_iff,Query.every (admitted_iff _),ForOf.Typed.Program.safe,Bool.and_eq_true]
  apply and_congr Iff.rfl
  cases p.edit with
  | none => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | some w => rw [Query.require_iff,admitted_iff,allowed,Bool.and_eq_true]

def evaluate (p : Program) : Query.Op (Final World) :=
  (setup p).bind fun _ => execute (machine p.edit) [] (p.values.length+1) .undef p.start

theorem evaluated (p : Program) (r : Final World) :
    Trace (evaluate p) () r () ↔ p.eval = some r := by
  rw [Trace,Query.trace,evaluate,Query.bind,ForOf.Typed.Program.eval]
  by_cases ok : p.safe = true
  · rw [ite_eq_left ok,(setup_iff _).mpr ok]
    dsimp only [Bind.bind,Option.bind]
    rw [execute_eq (model _)]
  · rw [ite_eq_right ok]
    cases h : Query.eval (setup p) with
    | none => rfl
    | some v => cases v;exact False.elim (ok ((setup_iff _).mp h))

def observe (p : Program) (r : Final World) : Query.Op Unit :=
  insist (decide (r.why = .exhausted)) (insist r.state.expected.isEmpty
    (Query.compare (.done r.state.index) (.done p.count) ForOf.sameNat))

theorem observed (p : Program) (r : Final World) :
    Trace (observe p r) () () () ↔ p.valid r = true := by
  rw [Trace,Query.trace,observe,Query.require_iff,Query.require_iff,Query.compare_iff,
    ForOf.Typed.Program.valid,Bool.and_eq_true,Bool.and_eq_true,and_assoc]
  rfl

def profile : ForOfComposition.Profile Program (Final World) :=
  ⟨ForOf.Typed.profile,evaluate,observe,evaluated,observed⟩

end JsProof.Test262.ForOfTypedComposition

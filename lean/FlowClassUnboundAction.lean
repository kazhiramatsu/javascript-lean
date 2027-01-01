import FlowClassUnboundResolve
import FlowClassCompound

/-! Vary only the evaluation order in the reference. The operator
    continuation, effects and eventual observation remain identical. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperUnbound.UnboundFlow
open Values (Text)
open Objects
open GeneratorMeta (V key num)
open ObjectBox (World State)
open CompoundAccess (plain constant)
open SuperMethod.MethodFlow (Code Answer make layout noCalls no_calls)
open DeleteRedirect (derived start reference normal operations errorId Constructed)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test onBlocked)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain)
open Flow.OrdinarySuper (put put_iff compounds updates readAt read_iff write_iff)

def perform (msg : Text) (r : Resolve) (left : Left) : Action → Code Answer
  | .read =>
    next left fun ref =>
    next (readAt plain noCalls ref) fun pair => .done (.normal pair.2)
  | .assign n =>
    Flow.ObjectEffect.assign left (fun _ => none) (fun _ => .done (.normal (num n)))
      (put plain noCalls true)
  | .add n =>
    let a := SuperRef.compound plain true derived.prototype Delete.current
      (index msg) (constant (num n)) CompoundEnv.applyOp
    let c := compounds plain noCalls true derived.prototype current
      (computed msg) (.done (.normal (num n))) Compound.arithmetic
    Flow.AssignExpr.compile {a with resolve := r} {c with resolve := left} (.binary .add)
  | .increment =>
    let a := SuperRef.update plain true derived.prototype Delete.current
      (index msg) Compound.arithmetic Compound.ArithmeticNumber.sum
    let c := updates plain noCalls true derived.prototype current (computed msg) Compound.arithmetic
    Flow.UpdateExpr.compile {a with resolve := r} {c with resolve := left} ⟨.inc,.after⟩

theorem perform_iff {r left} (exactRef : Implements machine left r) (msg a) :
    Implements machine (perform msg r left a) (fun h => a.run msg r h) := by
  cases a with
  | read =>
    apply chain exactRef
    intro ref
    apply chain (read_iff no_calls ref)
    exact fun _ => Implements.done _
  | assign n =>
    unfold perform Flow.ObjectEffect.assign Action.run Objects.Assignment.run
    apply chain exactRef
    intro ref
    apply chain (Implements.done (.normal (num n) : Answer))
    exact fun v => chain (put_iff no_calls true ref v) fun _ => Implements.done _
  | add n =>
    apply Flow.AssignExpr.compiled
    exact ⟨exactRef,read_iff no_calls,fun _ => Implements.done _,
      fun _ _ _ => Flow.AssignExpr.calculated,write_iff no_calls true⟩
  | increment =>
    apply Flow.UpdateExpr.compiled
    exact ⟨exactRef,read_iff no_calls,fun _ => Flow.AssignExpr.converted,write_iff no_calls true⟩

def execute (p : Program) (r : Resolve) (left : Left) : Code Answer :=
  startUp.bind fun _ => perform p.text r left p.action

theorem execute_effect {r left} (exactRef : Implements machine left r) (p) :
    effect (execute p r left) CompoundEnv.initial = p.action.run p.text r start := by
  rw [execute,sequence,starts]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  exact effect_of_implements (perform_iff exactRef _ _) _

end JsProof.Test262.SuperUnbound.UnboundFlow

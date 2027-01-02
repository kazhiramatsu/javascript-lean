import FlowFunctionReturnCatch
import FlowFunctionReturnCapture
import FlowFunctionReturnGlobals

/-!
A whole-program execution starts at the intrinsic heap and builds its
functions. The legacy evaluator observes only the list of assertion values.
The VM produces the actual heap as well. This allows an arbitrary
continuation to use the same closure registry and global bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionReturnComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Calls Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (World State Frame Closure Mode Env enter reject setup readAt putAt)
variable {A B : Type} {h t u : World} {i j : ObjectId} {x y : V}
  {strict : Bool} {p : FunctionReturn.Program}
open EvalBaseComposition (fresh fresh_eq Models Compiled)
open FunctionNew.Base (Body returned)
open FunctionNewComposition (ordinary ordinary_eq contains contains_eq)
variable {source : Body State} {impl : Compiled State}

open FunctionReturn (val)
abbrev Script := FunctionReturn.Program

def initial : Script → World
  | .fields .. => FunctionNew.base {globals := FunctionReturn.Globals.initialBindings}
  | _ => FunctionNew.base {}

def start (name : String) (arity : Nat) : Code World Unit :=
  (ordinary name arity).bind fun _ => .done ()

def startFactory : Code World Unit :=
  (start "FACTORY" 0).bind fun _ =>
    (fresh {prototype := some 0}).bind fun error =>
      (fresh {prototype := some error}).bind fun _ =>
        (fresh {prototype := some 0}).bind fun _ => .done ()

def build : Script → Code World Unit
  | .fields .. => start "__FACTORY" 2
  | .primitive .. => start "__func" 1
  | .literal .. | .step .. | .append .. => start "__func" 2
  | .identity .. => start "__FUNC" 0
  | _ => startFactory

def root : Script → World
  | .fields .. => FunctionReturn.Globals.realm
  | .primitive .. => setup "__func" 1
  | .literal .. | .step .. | .append .. => setup "__func" 2
  | .identity .. => setup "__FUNC" 0
  | _ => FunctionReturn.Factory.realm

theorem build_eq (p : Script) : store (build p) (initial p) = some (root p) := by
  cases p <;> rfl

def lift (a : Code World A) (emit : A → List V) : Code World (List V) :=
  a.bind fun v => .done (emit v)

theorem lift_eq (a : Code World A) (emit : A → List V) (h) :
    answer (lift a emit) h = (answer a h).map emit := by
  rw [lift,after,answer]
  cases effect a h <;> rfl

theorem lift_bind (a : Code World A) (emit : A → List V) (h) :
    answer (lift a emit) h = (do pure (emit (← answer a h))) := by
  rw [lift_eq]
  cases answer a h <;> rfl

def runBody (strict : Bool) : Script → Code World (List V)
  | .fields _ t => inspect (fields strict t) readings
  | .primitive _ x y d =>
    lift (pair (stop strict (val x) (val y) d) "foo" "bar") FunctionReturn.pairRead
  | .literal _ x y =>
    lift (pair (replacement strict (val x) (val y)) "first" "second") FunctionReturn.pairRead
  | .step dynamic x y _ =>
    runExport strict (if dynamic then .dynamic else .declaration) (val x) (val y) (num 1)
  | .append x y suffix s _ => runExport strict (.expression suffix) (val x) (val y) (val s)
  | .identity nested s => lift (identity strict nested [] (val s)) fun v => [v]
  | .assigned n _ => lift (completed strict (.assigned n)) fun v => [v]
  | .absent n => lift (caught strict (.absent n)) fun b => [flag b]
  | .localCall s _ => lift (completed strict (.localCall s)) fun v => [v]
  | .hidden s => lift (caught strict (.hidden s)) fun b => [flag b]
  | .beforeEval s => lift (caught strict (.beforeEval s)) fun b => [flag b]
  | .direct s => lift (completed strict (.direct s)) fun v => [v]

def run (strict : Bool) (p : Script) := (build p).bind fun _ => runBody strict p

theorem run_eq (strict p) :
    answer (run strict p) (initial p) = FunctionReturn.execute strict p := by
  have e : effect (run strict p) (initial p) = effect (runBody strict p) (root p) := by
    rw [run,resume,build_eq];rfl
  rw [answer,e,← answer]
  cases p with
  | fields _ t => exact observations strict t
  | primitive _ x y d =>
    rw [runBody,lift_eq,root,pair_eq (stopped strict _ _ d)];rfl
  | literal _ x y =>
    rw [runBody,lift_eq,root,pair_eq (replaced strict _ _)];rfl
  | step => exact runExport_eq ..
  | append => exact runExport_eq ..
  | identity nested s => rw [runBody,lift_bind,identity_eq];rfl
  | assigned | localCall | direct => unfold root; dsimp only [runBody]; rw [lift_bind,completed_eq];rfl
  | absent | hidden | beforeEval => unfold root; dsimp only [runBody]; rw [lift_bind,caught_eq];rfl

theorem run_iff {xs} :
    (∃ t, Trace (run strict p) (initial p) xs t) ↔ FunctionReturn.execute strict p = some xs := by
  rw [← answer_iff,run_eq]

theorem continuation {k : List V → Code World A} {a : A} (mode : p.mode.includes strict = true) :
    Trace ((run strict p).bind k) (initial p) a t ↔
      ∃ u, Trace (run strict p) (initial p) p.actual u ∧ Trace (k p.actual) u a t := by
  constructor
  · intro ran
    obtain ⟨xs,u,first,last⟩ := bind_iff.mp ran
    have eq := run_iff.mp ⟨u,first⟩
    rw [FunctionReturn.obtain_result strict p mode,Option.some.injEq] at eq
    exact ⟨u,eq.symm ▸ first,eq.symm ▸ last⟩
  · rintro ⟨u,first,last⟩; exact bind_iff.mpr ⟨_,_,first,last⟩

end JsProof.Test262.FunctionReturnComposition

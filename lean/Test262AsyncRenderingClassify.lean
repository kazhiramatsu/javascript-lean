import Test262AsyncRenderingMatcher

/-!
Callable proxy and bound-function diagnostics. The strings are witnesses for interpretation by nativeFunctionMatcher.js. These scripts have no uniquely determined test outcome under the standard alone.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncRendering
open Values (Text)
open AsyncNative (Receiver Obj stringify)

/-- The syntactic targets have no own apply, get trap or altered
prototype, and their [[Prototype]] chains contain Function.prototype.
Even a class constructor has [[Call]] despite rejecting a call. -/
inductive Target where
  | arrow | ordinary | asyncFn | generator | asyncGenerator
  | method | asyncMethod | asyncGeneratorMethod | bound | classCtor
  deriving Lean.ToExpr, DecidableEq

def Target.object (target : Target) (source : Text) : Obj :=
  match target with
  | .bound => .bound
  | _ => .captured source

theorem target_callable (t : Target) (source : Text) :
    (t.object source).callable = true := by
  cases t <;> rfl

/-- The apply trap is used only by [[Call]]. There is no get trap, so
a .apply read forwards to the inherited Function.prototype.apply.
Both symbol-named builtins are reached in the unmodified realm. -/
inductive Program where
  | bound | proxy (target : Target) | symbol
  deriving Lean.ToExpr

def subjects (s : Text) (getterPrefix : Bool) : Program → List Receiver
  | .bound => [.obj .bound]
  | .proxy t => [.obj (.proxy (t.object s)), .obj (.builtin Constraint.apply.initial)]
  | .symbol => [.obj (.builtin Constraint.symbolMatch.initial),
    .obj (.builtin (Constraint.symbolSpecies getterPrefix).initial)]

def names (getterPrefix : Bool) : Program → List Constraint
  | .bound => [.anonymous]
  | .proxy _ => [.anonymous,.apply]
  | .symbol => [.symbolMatch,.symbolSpecies getterPrefix]

theorem classification (p : Program) (s : Text) (getterPrefix : Bool) :
    (subjects s getterPrefix p).map stringify =
      (names getterPrefix p).map (fun c => AsyncNative.Result.native c.initial) := by
  cases p with
  | proxy t =>
    change stringify (.obj (.proxy (t.object s))) :: _ = _ :: _
    rw [(AsyncNative.proxy_iff _).mpr (target_callable t s)]
    rfl
  | _ => rfl

/-- An observation of each helper. A failed match interrupts the
Script, so a second call can occur only after a successful first one. -/
inductive Outcome where
  | done (calls : Nat) | failed (calls : Nat)
  deriving Lean.ToExpr, DecidableEq

def Outcome.next : Outcome → Outcome
  | .done n => .done (n+1)
  | .failed n => .failed (n+1)

def run : List Text → Outcome
  | [] => .done 0
  | s :: ss => if accepts s then (run ss).next else .failed 1

inductive Compatible : List Constraint → List Text → Prop where
  | done : Compatible [] []
  | next {c : Constraint} : Permitted c.initial s →
      Compatible cs ss → Compatible (c :: cs) (s :: ss)

def render (ps : Parameters) (cs : List Constraint) : List Text :=
  cs.map (fun c => (Form.mk c.preferred ps).print)

theorem render_valid (cs : List Constraint) (ps : Parameters) :
    Compatible cs (render ps cs) := by
  induction cs with
  | nil => exact .done
  | cons c cs ih => exact .next (permitted c ps) ih

theorem render_done (cs : List Constraint) :
    run (render .empty cs) = .done cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change run ((Form.mk c.preferred .empty).print :: render .empty cs) = _
    rw [run,empty_accepted,ite_eq_left rfl,ih]
    rfl

theorem render_fails (c : Constraint) (cs : List Constraint) :
    run (render .template (c :: cs)) = .failed 1 := by
  change run ((Form.mk c.preferred .template).print :: render .template cs) = _
  rw [run,template_rejected]
  rfl

theorem both (p : Program) (getterPrefix : Bool) :
    let cs := names getterPrefix p
    (∃ ss, Compatible cs ss ∧ run ss = .done cs.length) ∧
    (∃ ss, Compatible cs ss ∧ run ss = .failed 1) := by
  dsimp only
  refine ⟨⟨_,render_valid _ .empty,render_done _⟩,
    ⟨_,render_valid _ .template,?_⟩⟩
  cases p <;> exact render_fails _ _

theorem caught_second (c d : Constraint) :
    ∃ ss, Compatible [c,d] ss ∧ run ss = .failed 2 := by
  refine ⟨_,.next (permitted c .empty) (.next (permitted d .template) .done),?_⟩
  rw [run,empty_accepted,ite_eq_left rfl,run,template_rejected]
  rfl

end JsProof.Test262.AsyncRendering

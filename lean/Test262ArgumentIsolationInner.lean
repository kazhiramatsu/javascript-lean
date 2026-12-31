import Test262ArgumentIsolationChild

/-! Only an actually called nested function evaluates its body. A normal empty try cannot enter its catch. The dormant var/closure form is checked syntactically and rejected on attempted execution. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIsolation
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)

inductive Nested where
  | set (shadow : Bool) (n : Nat)
  | eval (shadow : Bool)
  | catchOnly
  | declaration (invoke : Bool) (n : Nat)
  | dormantVar
  deriving Lean.ToExpr

def Nested.formals : Nested → List String
  | .set true _ | .eval true => ["p"]
  | _ => []

def Nested.exportsP : Nested → Bool
  | .set false _ | .eval false => true
  | _ => false

def nestedBody (m : Frame) : Nested → Option (List Text × Frame)
  | .set _ n => do return ([],← ArgumentScripts.advance true false m (parameter "p" n))
  | .eval _ => do
    let (s,_,t) ← invokeEval m
    return ([s],t)
  | .catchOnly => some ([],m)
  | .declaration invoke n => do return ([],← bindAndWrite m invoke n)
  | .dormantVar => none

inductive Inside (m : Frame) : Nested → List Text → Frame → Prop
  | write {shadow n t} : ArgumentScripts.Transition true false m (parameter "p" n) t →
      Inside m (.set shadow n) [] t
  | eval {shadow s v t} : Evaluated m s v t → Inside m (.eval shadow) [s] t
  | normalTry : Inside m .catchOnly [] m
  | bound {invoke n t h} : bindFunction m = some h →
      (if invoke then Reassigned h n t else ArgumentScripts.Transition true false h (parameter "p" n) t) →
      Inside m (.declaration invoke n) [] t

theorem inside {m body ss t} (ok : nestedBody m body = some (ss,t)) : Inside m body ss t := by
  cases body with
  | set shadow n =>
    rw [nestedBody] at ok
    obtain ⟨u,h,r⟩ := unpack ok
    cases r
    exact .write (ArgumentScripts.advance_iff.mp h)
  | eval shadow =>
    rw [nestedBody] at ok
    obtain ⟨⟨input,v,u⟩,h,r⟩ := unpack ok
    cases r
    exact .eval (evaluated h)
  | catchOnly => cases ok;exact .normalTry
  | declaration invoke n =>
    rw [nestedBody] at ok
    obtain ⟨u,h,r⟩ := unpack ok
    cases r
    obtain ⟨_,built,w⟩ := local_p h
    exact .bound built w
  | dormantVar => cases ok

def nested (m : Frame) (f : Nested) : Option (List Text × Frame) := do
  let child ← start ⟨true,f.formals⟩ [] m.heap []
  let (ss,u) ← nestedBody child f
  return (ss,← leave f.exportsP m u)

def NestedCall (m : Frame) (f : Nested) (ss : List Text) (t : Frame) :=
  ∃ child u, Entered ⟨true,f.formals⟩ [] m.heap [] child ∧
    m.heap.node child.id = none ∧ Inside child f ss u ∧
    leave f.exportsP m u = some t ∧
    DescriptorScripts.lookup t.heap "arguments" = DescriptorScripts.lookup m.heap "arguments"

theorem nested_call {m f ss t} (ok : nested m f = some (ss,t)) : NestedCall m f ss t := by
  unfold nested at ok
  obtain ⟨child,a,r⟩ := unpack ok
  obtain ⟨⟨raw,u⟩,b,r⟩ := unpack r
  obtain ⟨v,c,r⟩ := unpack r
  cases r
  exact ⟨child,u,entered a,(actual_id (entered a)).2,inside b,c,arguments_restored c⟩

end JsProof.Test262.ArgumentIsolation

import Test262RegExpMeasuredCall
import Test262RegExpDirectionalRun
import Test262RegExpGroupViewObserve
import Test262RegExpTrackBindings

/-! Evaluate a complete call expression and inspect its actual result.
A retained result feeds both compareArray and the subsequent groups read. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMeasured
open Objects
open Values (Text Datum)
open Objects.RegExpMeasured (Term Rule)

open StringScripts (World)
open PrimitiveHome (key)

structure Expr where
  method : RegExpDirectional.Method
  pattern : Literal
  input : Text
  deriving Lean.ToExpr

def evaluate (e : Expr) (h : World) : Option (Objects.Value × World) := do
  guard (Strings.allowed e.input)
  call e.pattern e.input h e.method

def Evaluated (e : Expr) (h : World) (v : Objects.Value) (t : World) :=
  Text.Representable e.input ∧ Called e.pattern e.input h e.method v t

theorem evaluated (ok : evaluate e h = some (v,t)) : Evaluated e h v t := by
  obtain ⟨_,valid,hit⟩ := Assign.bind_some_iff.mp ok
  exact ⟨Strings.allowed_iff.mp (GeneratorMeta.guarded valid),called hit⟩

inductive Goal where
  | plain (want : RegExpDirectional.Expected)
  | saved (name : String) (want : List Datum) (field value : Text)
  deriving Lean.ToExpr

def observe (v : Objects.Value) (h : World) : Goal → Option World
  | .plain want => RegExpDirectional.inspect h v want
  | .saved name want field value => do
    let .object i := v | none
    let e ← RegExpTrack.start StringPattern.initial false [name]
    let _ ← e.initialize (key name) v
    let u ← RegExpGroupView.checkArray h i want
    RegExpGroupView.observe u i false (.value field value)

inductive Observed (v : Objects.Value) (h : World) : Goal → World → Prop where
  | plain : RegExpDirectional.Observed h v g t → Observed v h (.plain g) t
  | saved {g : TopLevel.Env} : v = .object i →
      (∀ strict, RegExpTrack.Started StringPattern.initial strict false [name] e ∧
        e.read (.script strict) (key name) = none ∧
        g.read (.script strict) (key name) = some v) →
      RegExpGroupView.ComparedTo h i want u →
      RegExpGroupView.Observed u i false (.value field value) t →
      Observed v h (.saved name want field value) t

theorem observed (ok : observe v h goal = some t) : Observed v h goal t := by
  cases goal with
  | plain => exact .plain (RegExpDirectional.observed ok)
  | saved =>
    cases v with
    | primitive | symbol => cases ok
    | object i =>
      obtain ⟨e,scope,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨g,init,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨u,arr,done⟩ := Assign.bind_some_iff.mp rest
      exact .saved (g := g) rfl
        (fun strict => ⟨RegExpTrack.started strict scope,(RegExpTrack.initialized strict init).2⟩)
        (RegExpGroupView.compared arr) (RegExpGroupView.observed done)

end JsProof.Test262.RegExpMeasured

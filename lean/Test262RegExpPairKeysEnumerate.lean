import Test262RegExpPairKeysOwner

/-! Object.keys is resolved before its argument. The method reference
is retained while the RegExp executes. The groups' ordinary own keys,
descriptor probes and dense result array determine the assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpPairKeys
open Objects
open Values (Text Datum)
open StringScripts (World)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpDirectional (Frame)
open RegExpGroupView (keysPath checkKeys CheckedKeys checkedKeys)
open RegExpMatch (resolve Resolved resolved)

structure KeyCheck where
  input : Text
  expected : List Text
  deriving Lean.ToExpr

def enumerate (name : String) (p : Literal) (x : Frame) (e : Env) :
    List KeyCheck → World → Option World
  | [],h => some h
  | r::rs,h => do
    guard (resolve h keysPath)
    let (i,u) ← invoke name p x e r.input h
    let w ← checkKeys u i false r.expected
    enumerate name p x e rs w

inductive Enumerated (name : String) (p : Literal) (x : Frame) (e : Env) :
    List KeyCheck → World → World → Prop where
  | nil : Enumerated name p x e [] h h
  | cons : Resolved h keysPath → Invoked name p x e r.input h i u →
      CheckedKeys u i false r.expected w → Enumerated name p x e rs w t →
      Enumerated name p x e (r::rs) h t

theorem enumerated (ok : enumerate name p x e rs h = some t) :
    Enumerated name p x e rs h t := by
  induction rs generalizing h with
  | nil => cases ok;exact .nil
  | cons _ _ ih =>
    rw [enumerate] at ok
    obtain ⟨_,method,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨i,u⟩,hit,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨w,check,done⟩ := Assign.bind_some_iff.mp more
    exact .cons (resolved (GeneratorMeta.guarded method)) (invoked hit)
      (checkedKeys check) (ih done)

end JsProof.Test262.RegExpPairKeys

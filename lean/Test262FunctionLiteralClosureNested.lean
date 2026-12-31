import Test262FunctionLiteralClosureCaptured

/-! A named function expression extends the environment with its own immutable binding before its first call. The anonymous function captures that binding across the activation for the omitted formal. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionLiteralClosure
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionReturn (Env Frame enter)
open Values (Number)

inductive Pick where
  | selfName | formal
  deriving Lean.ToExpr

def Pick.text : Pick → String
  | .selfName => "g"
  | .formal => "a"

def inner (strict : Bool) (g : ObjectId) : Frame :=
  let outer := enter strict ["a"] [] (Environment "g" (.object g))
  enter strict [] [] (outer.localNames ++ outer.captured)

theorem private_self (strict g) :
    (inner strict g).get "g" = some (.object g) ∧
    (inner strict g).get "a" = some .undef :=
  ⟨FunctionReturn.captured rfl rfl,FunctionReturn.captured rfl rfl⟩

def kindOf (g : ObjectId) : V → Option Text
  | .object i => if i = g then some (ascii "function") else none
  | .primitive .undef => some (ascii "undefined")
  | _ => none

def kind (pick : Pick) := match pick with
  | .selfName => ascii "function"
  | .formal => ascii "undefined"

def Captures (pick : Pick) (expected : Text) := ∀ (strict : Bool) (h : Store),
  let (g,t) := FunctionNew.ordinary h "g" 1
  let (anon,u) := FunctionNew.ordinary t "" 0
  g ≠ anon ∧ u.node g = some (FunctionNew.ordinaryFunction "g" 1 h.nodes.length) ∧
    ∃ v, (inner strict g).get pick.text = some v ∧ kindOf g v = some expected

theorem function_kind (g : ObjectId) : kindOf g (.object g) = some (ascii "function") := by
  simp only [kindOf,ite_true]

theorem captures (pick : Pick) : Captures pick (kind pick) := by
  intro strict h
  have a := (fresh h "g" 1).2
  let f := FunctionNew.ordinary h "g" 1
  have b := FunctionNew.pair f.2 "" 0
  have ne : f.1 ≠ (FunctionNew.ordinary f.2 "" 0).1 := by
    intro eq
    change f.2.node f.1 = some _ at a
    have gone : f.2.node (FunctionNew.ordinary f.2 "" 0).1 = none := b.2.2.1
    rw [eq,gone] at a
    cases a
  refine ⟨ne,b.2.2.2.2.2.1 _ _ a,?_⟩
  cases pick with
  | selfName =>
    exact ⟨_,(private_self strict f.1).1,function_kind f.1⟩
  | formal => exact ⟨_,(private_self strict f.1).2,rfl⟩

end JsProof.Test262.FunctionLiteralClosure

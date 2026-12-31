import Test262FunctionLiteralClosureRealm

/-! The make function receives a callback and returns a newly allocated ordinary object. Its other property stores an independent two-argument function. Both calls occur before any method is invoked. -/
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

structure Member where
  receiver : ObjectId
  callback : ObjectId
  multiply : ObjectId
  negate : Bool
  scope : Env

def make (h : Store) (z : Number) (flip : Bool) : Member × Store :=
  let (g,t) := FunctionNew.ordinary h "" 1
  let (o,u) := newObject t []
  let (f,w) := FunctionNew.ordinary u "f" 2
  let v := w.setNode o {prototype := some 0,properties := [data "f" (.object f),data "g" (.object g)]}
  (⟨o,g,f,flip,Environment "z" (.primitive (.number z))⟩,v)

structure Pair where
  x : Member
  y : Member
  heap : Store

def prepared (z : Number) (flipX flipY : Bool) : Pair :=
  let (x,t) := make origin z flipX
  let (y,u) := make t z flipY
  ⟨x,y,u⟩

theorem distinct (z flipX flipY) :
    let p := prepared z flipX flipY
    p.x.receiver ≠ p.y.receiver ∧ p.x.callback ≠ p.y.callback ∧
    p.x.multiply ≠ p.y.multiply ∧ p.x.multiply ≠ p.x.callback ∧
    p.y.multiply ≠ p.y.callback := by
  change 6 ≠ (11:Nat) ∧ 5 ≠ (10:Nat) ∧ 8 ≠ (13:Nat) ∧ 8 ≠ (5:Nat) ∧ 13 ≠ (10:Nat)
  decide

end JsProof.Test262.FunctionLiteralClosure

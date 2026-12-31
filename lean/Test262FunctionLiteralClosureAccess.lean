import Test262FunctionLiteralClosureMembers

/-! Follow callg(o,c) through its two parameter bindings and ordinary member read to the captured environment. The dormant f member cannot substitute for the callback. -/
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

def closure (strict : Bool) (m : Member) (x : Number) :=
  enter strict ["c"] [.primitive (.number x)] m.scope

def wrapper (strict : Bool) (m : Member) (x : Number) :=
  enter strict ["o","c"] [.object m.receiver,.primitive (.number x)]

def Receiver (strict : Bool) (h : Store) (m : Member) (x : Number) :=
  parameter strict m.callback = some (.object m.callback) ∧
  (wrapper strict m x).get "o" = some (.object m.receiver) ∧
  (wrapper strict m x).get "c" = some (.primitive (.number x)) ∧
  FunctionHeritage.Picked h m.receiver (key "g") m.callback ∧
  FunctionHeritage.Picked h m.receiver (key "f") m.multiply ∧
  (closure strict m x).get "c" = some (.primitive (.number x))

theorem received (strict z flipX flipY a b) :
    let p := prepared z flipX flipY
    Receiver strict p.heap p.x a ∧ Receiver strict p.heap p.y b := by
  exact ⟨⟨rfl,rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl⟩,
    ⟨rfl,rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl⟩⟩

def HasZ (strict : Bool) (m : Member) (x z : Number) :=
  (closure strict m x).get "z" = some (.primitive (.number z))

theorem shared (strict z flipX flipY a b) :
    let p := prepared z flipX flipY
    HasZ strict p.x a z ∧ HasZ strict p.y b z :=
  ⟨FunctionReturn.captured rfl rfl,FunctionReturn.captured rfl rfl⟩

end JsProof.Test262.FunctionLiteralClosure

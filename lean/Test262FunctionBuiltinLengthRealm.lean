import ObjectFunctionSurface
import Test262Methods

/-! Observable heap projection of the global bindings, Function.prototype,
Math, Array.prototype and Object.defineProperty. The eval value is only
a reference here. There is no call to eval or dynamic compilation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBuiltinLength
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionSurface (read info intrinsic str)

def lengthKey := key "length"
def binding := key "fun"

def method (n : Nat) : Object :=
  {prototype:=some 1, properties:=[(lengthKey,info (num n))]}

def initial : Store :=
  ⟨[{properties:=[(key "hasOwnProperty",intrinsic 7)]},
    {prototype:=some 0,properties:=[(lengthKey,info (num 0))]},
    {prototype:=some 0,properties:=[(key "sin",intrinsic 4),(key "hypot",intrinsic 8)]},
    {prototype:=some 0,properties:=[(key "map",intrinsic 5)]},
    method 1, method 1, method 1, method 1, method 2, method 3,
    (method 1).put (key "prototype") (.data (.object 3) false false false),
    (method 1).put (key "defineProperty") (intrinsic 9),
    {prototype:=some 0,properties:=[(binding,.data .undef true true false),
      (key "Math",intrinsic 2),(key "Array",intrinsic 10),(key "Object",intrinsic 11),
      (key "eval",intrinsic 6)]}],()⟩

def host := 12

def table (global : String) (owner : List String) (label : String) (n : Nat) :=
  Test262.Properties.lookup (Test262.Properties.standard global)
    ⟨owner ++ [label],"length",none,false,false,true⟩ =
    some ⟨⟨owner,label,label,n⟩,.length⟩

def Tables :=
  table "Math" ["Math"] "sin" 1 ∧
  table "Math" ["Math"] "hypot" 2 ∧
  table "Array" ["Array","prototype"] "map" 1 ∧
  table "Object" ["Object","prototype"] "hasOwnProperty" 1 ∧
  table "Object" ["Object"] "defineProperty" 3

theorem tables : Tables := ⟨by rfl',by rfl',by rfl',by rfl',by rfl'⟩

inductive Target where
  | sin | map | eval
  deriving Lean.ToExpr

def Target.atId : Target → ObjectId
  | .sin => 4
  | .map => 5
  | .eval => 6

def Target.path : Target → List String
  | .sin => ["Math","sin"]
  | .map => ["Array","prototype","map"]
  | .eval => ["eval"]

inductive Path (h : Store) : ObjectId → List String → ObjectId → Prop where
  | here : Path h i [] i
  | step (get : Get FunctionSurface.call h i (key x) (.object i) 4 (.normal (.object j),h))
      (rest : Path h j xs k) : Path h i (x::xs) k

def Projected (p : Target) :=
  Path initial host p.path p.atId ∧ initial.node p.atId = some (method 1)

theorem projected (p : Target) : Projected p := by
  cases p with
  | sin =>
    exact ⟨.step (j:=2) (get_iff.mpr rfl) (.step (j:=4) (get_iff.mpr rfl) .here),rfl⟩
  | map =>
    exact ⟨.step (j:=10) (get_iff.mpr rfl) (.step (j:=3) (get_iff.mpr rfl)
      (.step (j:=5) (get_iff.mpr rfl) .here)),rfl⟩
  | eval => exact ⟨.step (j:=6) (get_iff.mpr rfl) .here,rfl⟩

end JsProof.Test262.FunctionBuiltinLength

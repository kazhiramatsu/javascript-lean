import Test262FunctionNativeSpellingsTargets

/-! An unmodified realm projected to the holder of each claim. The
accessor cases inspect the descriptor, without invoking either hook. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNativeSpellings
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)
open JsProof.Test262.AsyncNative (Receiver Obj stringify)

def input (name : String) : Store :=
  ⟨[{}, {prototype:=some 0},{prototype:=some 1,properties:=[
    (key "length",FunctionSurface.info (num 0)),
    (key "name",FunctionSurface.info (FunctionSurface.str name))]}],()⟩

def afterBind (name : String) : Store :=
  ((BoundMetadata.bind FunctionSurface.call 2 0 (input name)).getD
    (.typeError,input name)).2

def Bound (name : String) :=
  ∃ h, BoundMetadata.Bound FunctionSurface.call 2 0 (input name) (.normal 3,h) ∧
    FunctionSurface.read h 3 (key "name") =
      some (.primitive (.text (ascii "bound " ++ ascii name))) ∧
    FunctionSurface.read h 3 (key "length") = some (num 0)

theorem bound_wrapper (name : String) (supported : name = "" ∨ name = "fn") : Bound name := by
  refine ⟨afterBind name,BoundMetadata.bind_iff.mp ?_,?_,?_⟩ <;>
    rcases supported with rfl | rfl <;> rfl'

def sideKey := Key.symbol Symbols.Constant.split.id
def parents : Object :=
  {properties:=[(key "__proto__",.accessor (some 6) (some 7) false true)]}
def pattern : Object :=
  {prototype:=some 0,properties:=[
    (key "flags",.accessor (some 4) none false true),
    (sideKey,.data (.object 5) true false true)]}
def accessors : Store :=
  ⟨[parents,{prototype:=some 0},pattern,{}, {prototype:=some 1},
      {prototype:=some 1},{prototype:=some 1},{prototype:=some 1}],()⟩

def method (owner : String) (name : String) (n : Nat) : Method :=
  ⟨[owner,"prototype"],name,name,n⟩

def Resolved : Target → Prop
  | .anonymous => Bound ""
  | .named => Bound "fn"
  | .array => intrinsicArity "Array" = some 1
  | .objectText => Constructors.Binds (standard "Object") ["Object","prototype","toString"]
      (method "Object" "toString" 0)
  | .decode => intrinsicArity "decodeURI" = some 1
  | .sine => Constructors.Binds (standard "Math") ["Math","asin"] ⟨["Math"],"asin","asin",1⟩
  | .blink => Constructors.Binds (AnnexMethods.library "String") ["String","prototype","blink"]
      (method "String" "blink" 0)
  | .split => Get FunctionSurface.call accessors 2 sideKey (.object 2) 1
      (.normal (.object 5),accessors)
  | .flags => pattern.own (key "flags") = some (.accessor (some 4) none false true)
  | .readProto | .writeProto => parents.own (key "__proto__") =
      some (.accessor (some 6) (some 7) false true)

theorem resolved (t : Target) : Resolved t := by
  cases t with
  | anonymous => exact bound_wrapper _ (.inl rfl)
  | named => exact bound_wrapper _ (.inr rfl)
  | split => exact get_iff.mpr rfl
  | _ => rfl

end JsProof.Test262.FunctionNativeSpellings

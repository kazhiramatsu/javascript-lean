import Test262FunctionLiteralClosureNested
import ObjectTag
import ObjectExoticPrimitive
import Test262SymbolIdentity

/-! For the object built by the literal, ToPrimitive first tests for a symbol hook. valueOf returns the receiver. toString classifies it using its internal slots and the observable @@toStringTag read. -/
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

def tagging : Tagging.Operations Unit where
  realm := ⟨0,fun _ => none,fun s _ _ => s⟩
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots _ _ := {}
  get h i k receiver := Objects.get FunctionSurface.call h i k receiver 4

def convert : Conversion.Operations Unit where
  get := FunctionHeritage.readAt
  callable _ v := decide (v = .object 2) || decide (v = .object 3)
  call h f v args := match f,v,args with
    | .object 2,.object i,[] => some (.normal (.object i),h)
    | .object 3,.object i,[] => Tagging.run tagging h (.object i)
    | _,_,_ => none

def sym := Symbols.Constant.toPrimitive.id
def text (h : Store) (i : ObjectId) : Option (Outcome Unit V) :=
  Conversion.Exotic.run convert sym h none (.object i)

def Normal (h : Store) (i : ObjectId) :=
  Get FunctionSurface.call h i (.symbol sym) (.object i) 4 (.normal .undef,h) ∧
  FunctionHeritage.Picked h i Conversion.valueOfKey 2 ∧
  FunctionHeritage.Picked h i Conversion.toStringKey 3

def unaltered (h : Store) (i : ObjectId) :=
  decide (FunctionSurface.read h i (.symbol sym) = some .undef) &&
  decide (FunctionHeritage.project h i Conversion.valueOfKey = some 2) &&
  decide (FunctionHeritage.project h i Conversion.toStringKey = some 3)

theorem normal {h i} (ok : unaltered h i = true) : Normal h i := by
  obtain ⟨rest,c⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp rest
  exact ⟨FunctionSurface.read_get (of_decide_eq_true a),FunctionHeritage.picked (of_decide_eq_true b),
    FunctionHeritage.picked (of_decide_eq_true c)⟩

end JsProof.Test262.FunctionLiteralClosure

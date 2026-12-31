import Test262FunctionHeritageRead
import Test262FunctionReturnFrame

/-! Project the relevant ordinary intrinsics into a heap with object prototype at 0 and function prototype at 1. Object literals create fresh data entries. Anonymous functions reserve their own prototype and identity. -/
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

def origin : Store := ⟨[
    {properties := [
      (Conversion.valueOfKey,FunctionSurface.intrinsic 2),
      (Conversion.toStringKey,FunctionSurface.intrinsic 3)]},
    {prototype := some 0},{prototype := some 1},{prototype := some 1}],()⟩

def data (s : String) (v : V) : Key × Descriptor := (key s,.data v true true true)
def newObject (h : Store) (fields : List (Key × Descriptor)) :=
  h.allocate {prototype := some 0,properties := fields}

def Environment (name : String) (v : V) : Env := [(name,v)]

def parameter (strict : Bool) (id : ObjectId) : Option V :=
  (enter strict ["g"] [.object id]).get "g"

theorem binds (strict id) : parameter strict id = some (.object id) := rfl

theorem fresh (h : Store) (name : String) (arity : Nat) :
    let (id,t) := FunctionNew.ordinary h name arity
    h.node id = none ∧ t.node id = some (FunctionNew.ordinaryFunction name arity h.nodes.length) :=
  ⟨(FunctionNew.pair h name arity).2.2.1,(FunctionNew.pair h name arity).2.2.2.2.1⟩

end JsProof.Test262.FunctionLiteralClosure

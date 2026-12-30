import ObjectLiteralProtocolResult
import Test262Methods
import Test262NumberText
import Test262Reflexivity

/-! The source's metadata assertions are read against the standard
entry. No expected operand participates in selecting the intrinsic. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.StringReplaceMatrix
open Objects
open Values (Text Number)
open LiteralCallback (Body Piece)
open LiteralMatrix (Row Loop Query data)
open LiteralProtocol (Home Own text)

def request : JsProof.Test262.Properties.Statement :=
  ⟨["String","prototype"],"replaceAll",none,true,false,true⟩

def method : JsProof.Test262.Properties.Method :=
  ⟨request.target,request.property,request.property,2⟩

def descriptor (k : JsProof.Test262.Properties.Field) :=
  JsProof.Test262.Properties.Site.descriptor ⟨method,k⟩ 1

def intrinsic : Heap Unit :=
  ⟨[{properties := [(.string (Tagging.ascii method.key),descriptor .method)]},
    {properties := [(Assign.lengthKey,descriptor .length),
      (.string (Tagging.ascii "name"),descriptor .name)]}],()⟩

def read (id : ObjectId) (word : String) (v : Objects.Value) : Prop :=
  Get LiteralMatrix.getter intrinsic id (.string (Tagging.ascii word)) (.object id) 1
    (.normal v,intrinsic)

def typeName : Objects.Value → Option Text
  | .object 1 => some (Tagging.ascii "function")
  | _ => none

theorem selected :
    JsProof.Test262.Properties.lookup (JsProof.Test262.Properties.standard "String") request =
      some ⟨method,.method⟩ := rfl

theorem definition :
    method ∈ JsProof.Test262.Properties.standard "String" :=
  (JsProof.Test262.Properties.lookup_site selected).1

theorem found : read 0 request.property (.object 1) := get_iff.mpr rfl

theorem arity : read 1 "length" (.primitive (.number (.ofNat method.length))) :=
  get_iff.mpr rfl

theorem function_name : read 1 "name" (text (Tagging.ascii method.name)) := get_iff.mpr rfl

theorem one_render : NumberText.render (.ofNat 1) = some [49] := by kernel_rfl

theorem numeric_coercion {n : Number} {s : Text} (ok : LiteralProtocol.one n = some s) :
    NumberText.render n = some s := by
  unfold LiteralProtocol.one at ok
  split at ok
  next same => cases ok;rw [same];exact one_render
  next => cases ok

end JsProof.Test262.StringReplaceMatrix

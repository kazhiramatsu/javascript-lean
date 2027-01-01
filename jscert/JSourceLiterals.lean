import JSourceValues

/-! Typed primitives, literal evaluation and the six internal tags.
The correspondence covers the source byte alphabet, including NUL.
String subtraction is intentionally restricted on both integer arguments. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Values Typed
variable {N : Type}

def asBytes (s : Bytes) : E .t_string := ⟨units (widen s),.utf16 _ (widenValid s)⟩
def asInteger (i : Int) : E .t_int := ⟨.z i,.integer i⟩

theorem concat (s t : Bytes) :
    F.string_concat_2 (asBytes s) (asBytes t) = asBytes (string_concat s t) := by
  apply Subtype.ext
  change op {} "string_concat" [units (widen s),units (widen t)] =
    units (widen (s ++ t))
  simp only [op,units,T.ok,List.all_cons,List.all_nil,widen,List.map_append]
  rfl

theorem substring (s : Bytes) {i n : Int} (start : 0 ≤ i) (count : 0 ≤ n) :
    F.string_sub_3 (asBytes s) (asInteger i) (asInteger n) = asBytes (string_sub s i n) :=
  Subtype.ext (Restore.sourceBytes {} s start count)

theorem fromString (rep : Encoding N) (s : Bytes) :
    F.prim_string_1 (asBytes s) = asPrim rep (.prim_string s) :=
  Subtype.ext (Erasure.payload_literal (.text (widen s))).prim_string

theorem fromNumber (rep : Encoding N) (n : N) :
    F.prim_number_1 ⟨num (rep.number n),.number _⟩ = asPrim rep (.prim_number n) :=
  Subtype.ext (Erasure.payload_literal (.number _)).prim_number

theorem fromBool (rep : Encoding N) (b : Bool) :
    F.prim_bool_1 (if b then F.true_0 else F.false_0) = asPrim rep (.prim_bool b) := by
  cases b
  · exact Subtype.ext (Erasure.payload_literal (.flag false)).prim_bool
  · exact Subtype.ext (Erasure.payload_literal (.flag true)).prim_bool

def asLiteral (rep : Encoding N) : Literal N → E .t_literal
  | .literal_null => ⟨_,.astNull⟩
  | .literal_bool b => ⟨_,.astBool b⟩
  | .literal_number n => ⟨_,.astNumber (.number (rep.number n))⟩
  | .literal_string s => F.literal_string_1 (asBytes s)

theorem literalText (rep : Encoding N) (s : Bytes) :
    (asLiteral rep (.literal_string s)).val = .node "literal_string" [units (widen s)] := by
  change op {} "literal_string" [units (widen s)] = _
  simp only [op,units,T.ok,List.all_cons,List.all_nil]
  rfl

def literalTree (rep : Encoding N) : Literal N → T
  | .literal_null => atom "literal_null"
  | .literal_bool b => .node "literal_bool" [flag b]
  | .literal_number n => .node "literal_number" [num (rep.number n)]
  | .literal_string s => .node "literal_string" [units (widen s)]

theorem literalForm (rep : Encoding N) (x : Literal N) :
    (asLiteral rep x).val = literalTree rep x := by
  cases x <;> first | rfl | apply literalText

theorem literalConversion (rep : Encoding N) (x : Literal N) :
    F.convert_literal_to_prim_1 (asLiteral rep x) = asPrim rep (convert_literal_to_prim x) := by
  apply Subtype.ext
  change op {} "convert_literal_to_prim" [(asLiteral rep x).val] =
    rawPrim rep (convert_literal_to_prim x)
  rw [literalForm]
  have ok : (literalTree rep x).ok = true := by
    cases x <;> simp [literalTree,atom,flag,num,units,T.ok]
  simp only [op,ok,List.all_cons,List.all_nil]
  cases x <;> rfl

theorem literalValue (rep : Encoding N) (x : Literal N) :
    F.value_prim_1 (F.convert_literal_to_prim_1 (asLiteral rep x)) =
      asVal rep (convert_literal_to_value x) := by
  rw [literalConversion,typedPrimitive]
  rfl

def asTag : Tag → E .t_type
  | .type_undef => F.type_undef_0
  | .type_null => F.type_null_0
  | .type_bool => F.type_bool_0
  | .type_number => F.type_number_0
  | .type_string => F.type_string_0
  | .type_object => F.type_object_0

theorem typeOf (rep : Encoding N) (v : Val N) :
    F.type_of_1 (asVal rep v) = asTag (type_of v) := by
  apply Subtype.ext
  change op {} "type_of" [rawVal rep v] = _
  have code : op {} "type_of" [rawVal rep v] =
      atom ("type_" ++ (rawVal rep v).ty) := by
    simp only [op,rawClean,List.all_cons,List.all_nil]
    rfl
  rw [code]
  cases v with
  | value_prim p => cases p <;> rfl
  | value_object => rfl

theorem primitiveType (rep : Encoding N) (p : Prim N) :
    F.type_of_1 (F.value_prim_1 (asPrim rep p)) = asTag (type_of_prim p) := by
  rw [typedPrimitive,typeOf]
  rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.concat
#print axioms JsProof.JSCert.Source.substring
#print axioms JsProof.JSCert.Source.fromString
#print axioms JsProof.JSCert.Source.fromNumber
#print axioms JsProof.JSCert.Source.fromBool
#print axioms JsProof.JSCert.Source.literalText
#print axioms JsProof.JSCert.Source.literalForm
#print axioms JsProof.JSCert.Source.literalConversion
#print axioms JsProof.JSCert.Source.literalValue
#print axioms JsProof.JSCert.Source.typeOf
#print axioms JsProof.JSCert.Source.primitiveType

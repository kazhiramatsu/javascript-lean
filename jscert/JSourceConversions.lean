import JSourceEquality

/-! A conversion uses a commitment to the abstract JSCert parser only
when the operand is text. In the other direction only a numeric operand
needs a formatting commitment. Each is local to the actual operand. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Values Typed
variable {N : Type} {ext : External N} {rep : Encoding N}

structure Numerals (ext : External N) (rep : Encoding N) : Prop extends Constants ext rep where
  one : rep.number ext.one = Number.ofNat 1

def Reads (ext : External N) (rep : Encoding N) : Prim N → Prop
  | .prim_string s => rep.number (ext.from_string s) = fromText (widen s)
  | _ => True

def Writes (ext : External N) (rep : Encoding N) : Prim N → Prop
  | .prim_number n => units (widen (ext.to_string n)) = text (numberString (rep.number n))
  | _ => True

def asNum (rep : Encoding N) (n : N) : E .t_number := ⟨num (rep.number n), .number _⟩

theorem numericPrim (e : Numerals ext rep) (p : Prim N) (r : Reads ext rep p) :
    toNum (datum rep p) = rep.number (convert_prim_to_number ext p) := by
  cases p with
  | prim_string => exact Eq.symm r
  | prim_number => rfl
  | prim_null => exact e.zero.symm
  | prim_undef => exact e.nan.symm
  | prim_bool b =>
    cases b
    · exact e.zero.symm
    · exact e.one.symm

theorem toNumber (e : Numerals ext rep) (p : Prim N) (r : Reads ext rep p) :
    F.convert_prim_to_number_1 (asPrim rep p) = asNum rep (convert_prim_to_number ext p) := by
  apply Subtype.ext
  change op {} "convert_prim_to_number" [rawPrim rep p] =
    num (rep.number (convert_prim_to_number ext p))
  rw [← numericPrim e p r]
  simp only [op,rawPrim,T.ok,List.all_cons,List.all_nil]
  rfl

theorem booleanText (b : Bool) :
    F.convert_bool_to_string_1 (if b then F.true_0 else F.false_0) =
      asBytes (convert_bool_to_string b) := by
  apply Subtype.ext
  have h : (if b then F.true_0 else F.false_0).val = flag b := by cases b <;> rfl
  change op {} "convert_bool_to_string" [(if b then F.true_0 else F.false_0).val] = _
  rw [h]
  simp only [op,flag,T.ok,List.all_cons,List.all_nil]
  cases b <;> rfl

theorem textPrim (p : Prim N) (w : Writes ext rep p) :
    toStr (datum rep p) = units (widen (convert_prim_to_string ext p)) := by
  cases p with
  | prim_number => exact Eq.symm w
  | prim_bool b => cases b <;> rfl
  | _ => rfl

theorem toText (p : Prim N) (w : Writes ext rep p) :
    F.convert_prim_to_string_1 (asPrim rep p) = asBytes (convert_prim_to_string ext p) := by
  apply Subtype.ext
  change op {} "convert_prim_to_string" [rawPrim rep p] = units (widen (convert_prim_to_string ext p))
  rw [← textPrim p w]
  simp only [op,rawPrim,T.ok,List.all_cons,List.all_nil]
  rfl

theorem typeofPrim (rep : Encoding N) (p : Prim N) (s : E .t_state) (ok : s.val.ok = true) :
    F.typeof_value_2 s (asVal rep (.value_prim p)) = asBytes (typeof_prim p) := by
  apply Subtype.ext
  change op {} "typeof_value" [s.val,rawPrim rep p] = _
  simp only [op,ok,rawPrim,T.ok,List.all_cons,List.all_nil]
  cases p <;> rfl

def propPrim : PropName N → Prim N
  | .propname_number n => .prim_number n
  | .propname_identifier s | .propname_string s => .prim_string s

def asName (rep : Encoding N) : PropName N → E .t_propname
  | .propname_number n => ⟨_,.numberName (asNum rep n).property⟩
  | .propname_identifier s => ⟨_,.name (asBytes s).property⟩
  | .propname_string s => ⟨_,.stringName (asBytes s).property⟩

theorem nameText (p : PropName N) (w : Writes ext rep (propPrim p)) :
    F.string_of_propname_1 (asName rep p) = asBytes (string_of_propname ext p) := by
  apply Subtype.ext
  have code : op {} "string_of_propname" [(asName rep p).val] = toStr (datum rep (propPrim p)) := by
    cases p <;> simp only [op,asName,asNum,asBytes,num,units,T.ok,List.all_cons,List.all_nil] <;> rfl
  change op {} "string_of_propname" [(asName rep p).val] = _
  rw [code,textPrim _ w]
  cases p <;> rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.numericPrim
#print axioms JsProof.JSCert.Source.toNumber
#print axioms JsProof.JSCert.Source.booleanText
#print axioms JsProof.JSCert.Source.textPrim
#print axioms JsProof.JSCert.Source.toText
#print axioms JsProof.JSCert.Source.typeofPrim
#print axioms JsProof.JSCert.Source.nameText

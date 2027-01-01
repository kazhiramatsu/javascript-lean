import JSourceStringProfile

/-! Exact, executable guards for both branches of the String exotic's
ToInt32/abs/ToString round trip. The known decimal keys below merely
avoid reducing the library's well-founded String.splitOn in the kernel.
All other inputs are checked with the same conversion functions. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)


set_option exponentiation.threshold 4096

def StringReplay.unitsOf (s : String) : Text := s.toList.map Char.toNat

def StringReplay.signed (k : Text) := signed32 (truncated (fromText k))

def StringReplay.printed (k : Text) := text (numberString (.ofNat (StringReplay.signed k).natAbs))

def StringReplay.cast (key : E .t_string) :=
  F.JsNumber_to_int32_1 (F.convert_prim_to_number_1 key)

def StringReplay.round (key : E .t_string) :=
  F.convert_prim_to_string_1 (F.abs_1 (StringReplay.cast key))

theorem StringReplay.decoded {name : Text} {key : E .t_string} (h : key.val = units name) :
    (StringReplay.cast key).val = .z (StringReplay.signed name) := by
  change op {} "JsNumber.to_int32"
    [op {} "convert_prim_to_number" [op {} "prim_string" [key.val]]] = _
  have p : Payload (units name) := payload_literal (.text _)
  rw [h,p.prim_string]
  have val : op {} "convert_prim_to_number" [units name] = num (fromText name) := by
    simp only [op,units,T.ok,List.all_cons,List.all_nil]
    rfl
  rw [val]
  simp only [op,num,T.ok,List.all_cons,List.all_nil]
  rfl

theorem StringReplay.rendered {name : Text} {key : E .t_string} (h : key.val = units name) :
    (StringReplay.round key).val = StringReplay.printed name := by
  let i := (StringReplay.signed name).natAbs
  have eq : F.abs_1 (StringReplay.cast key) = F.abs_1 (ByteIndex.integer i) := by
    apply Subtype.ext
    change op {} "abs" [(StringReplay.cast key).val] = op {} "abs" [.z i]
    rw [StringReplay.decoded h]
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl
  unfold StringReplay.round
  rw [eq]
  exact ByteIndex.formatted i

theorem StringReplay.changes {name : Text} {key : E .t_string} (h : key.val = units name) :
    key ≠ StringReplay.round key ↔ units name ≠ StringReplay.printed name := by
  rw [← StringReplay.rendered h,← h]
  exact ⟨fun ne e => ne (Subtype.ext e),fun ne e => ne (congrArg Subtype.val e)⟩

theorem StringReplay.decimal {k : Text} (s : String)
    (lexical : malformedNumberText k = false)
    (trim : (((k.dropWhile ByteIndex.spaces).reverse.dropWhile ByteIndex.spaces).reverse = k))
    (full : k.isEmpty = false) (ascii : k.any (· > 127) = false)
    (encoded : String.ofList (k.map Char.ofNat) = s)
    (dec : s.toLower.startsWith "0x" = false) :
    fromText k = (decimalParts s).getD .nan := by
  rw [fromText, lexical, ite_eq_right (by decide)]
  unfold fromTextUnchecked
  unfold ByteIndex.spaces at trim
  simp only [trim,full,ascii,encoded,dec,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  rfl

/-- The literal is the original string, the unsigned part and its
ASCII lowercase spelling are supplied separately and checked. -/
local macro "read_key " lit:str " core " core:str " lower " low:str : tactic => `(tactic| (
  rw [StringReplay.decimal $lit (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  have chops : ($low : String).splitOn "e" = [$low] ∧ ($low : String).splitOn "." = [$low] := by
    constructor
    all_goals
      rw [String.splitOn,ite_eq_right (by decide)]
      repeat'
        rw [String.splitOnAux]
        first
        | rw [ite_eq_left (by decide +kernel)]
          decide +kernel
        | rw [ite_eq_right (by decide +kernel),ite_eq_right (by decide +kernel)]
  have coreEq : (if ($lit : String).startsWith "-" || ($lit : String).startsWith "+"
      then (($lit : String).drop 1).toString else $lit) = $core := by decide +kernel
  have lower : ($core : String).toLower = $low := by decide +kernel
  have exp : "0".startsWith "+" = false := by decide +kernel
  have head : [$low].headD "" = $low := rfl
  have rest (s : String) : [$low][1]?.getD s = s := rfl
  have app : ($low : String) ++ "" = $low := by decide +kernel
  have int : "0".toInt? = some 0 := by
    simp only [String.toInt?,String.Slice.toInt?,String.Slice.toNat?,String.Slice.isNat,
      String.Slice.forIn_eq_forIn_toList,String.Slice.foldl_eq_foldl_toList,String.copy_toSlice]
    decide +kernel
  unfold decimalParts
  simp only [coreEq,lower,chops.1,chops.2,head,rest,app,exp,Bool.false_eq_true,↓reduceIte,int,
    String.toNat?,String.Slice.toNat?,String.Slice.isNat,
    String.Slice.forIn_eq_forIn_toList,String.Slice.foldl_eq_foldl_toList,String.copy_toSlice]
  decide +kernel))

theorem StringReplay.eleven : ByteIndex.Arithmetic 11 := by
  refine ⟨?_,by apply (T.beq_iff _ _).mp; decide +kernel⟩
  read_key "11" core "11" lower "11"

theorem StringReplay.foo : StringReplay.signed (StringReplay.unitsOf "foo") = 0 := by
  unfold StringReplay.signed
  read_key "foo" core "foo" lower "foo"

theorem StringReplay.nan : StringReplay.signed (StringReplay.unitsOf "NaN") = 0 := by
  unfold StringReplay.signed
  read_key "NaN" core "NaN" lower "nan"

theorem StringReplay.infinite : StringReplay.signed (StringReplay.unitsOf "Infinity") = 0 := by
  unfold StringReplay.signed
  rw [StringReplay.decimal "Infinity" (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem StringReplay.negative : StringReplay.signed (StringReplay.unitsOf "-1") = -1 := by
  unfold StringReplay.signed
  read_key "-1" core "1" lower "1"

theorem StringReplay.wrapped :
    StringReplay.signed (StringReplay.unitsOf "4294967295") = -1 := by
  unfold StringReplay.signed
  read_key "4294967295" core "4294967295" lower "4294967295"


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringReplay.decoded
#print axioms JsProof.JSCert.Source.StringReplay.rendered
#print axioms JsProof.JSCert.Source.StringReplay.changes
#print axioms JsProof.JSCert.Source.StringReplay.decimal
#print axioms JsProof.JSCert.Source.StringReplay.eleven
#print axioms JsProof.JSCert.Source.StringReplay.foo
#print axioms JsProof.JSCert.Source.StringReplay.nan
#print axioms JsProof.JSCert.Source.StringReplay.infinite
#print axioms JsProof.JSCert.Source.StringReplay.negative
#print axioms JsProof.JSCert.Source.StringReplay.wrapped

import Test262ByteConversions
import Test262Reflexivity
import Lean.Elab.Term

/-! Compile once with the pinned harness file present in this directory.
The elaborator proposes one cut and one decoded list per column. Every
cut, every list and their concatenation are rechecked by the kernel. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ByteConversionValues
open ByteConversions

def source := include_str "byteConversionValues.js"

elab "byteColumn%" index:num file:str : term => do
  let s ← IO.FS.readFile file.getString
  let lines := s.splitOn "\n"
  let ends := (fields.map fun f =>
    lines.findIdx (fun x => x.startsWith ("    " ++ f.name ++ ": ["))) ++ [lines.length]
  let i := index.getNat
  let stop := ends[i]?.getD 0
  let start := if i = 0 then 0 else ends[i-1]?.getD 0
  let part := String.intercalate "\n" ((lines.drop start).take (stop-start))
  let field := if i = 0 then none else fields[i-1]?
  let some values := parse field part | throwError "invalid numeric column"
  return Lean.toExpr (part,values)

private def values : String × Column := byteColumn% 0 "byteConversionValues.js"
private def int8 : String × Column := byteColumn% 1 "byteConversionValues.js"
private def uint8 : String × Column := byteColumn% 2 "byteConversionValues.js"
private def clamped : String × Column := byteColumn% 3 "byteConversionValues.js"
private def int16 : String × Column := byteColumn% 4 "byteConversionValues.js"
private def uint16 : String × Column := byteColumn% 5 "byteConversionValues.js"
private def int32 : String × Column := byteColumn% 6 "byteConversionValues.js"
private def uint32 : String × Column := byteColumn% 7 "byteConversionValues.js"
private def float16 : String × Column := byteColumn% 8 "byteConversionValues.js"
private def float32 : String × Column := byteColumn% 9 "byteConversionValues.js"
private def float64 : String × Column := byteColumn% 10 "byteConversionValues.js"

private def raw : Raw :=
  ⟨values.1,fun
    | .int8 => int8.1
    | .uint8 => uint8.1
    | .clamped => clamped.1
    | .int16 => int16.1
    | .uint16 => uint16.1
    | .int32 => int32.1
    | .uint32 => uint32.1
    | .float16 => float16.1
    | .float32 => float32.1
    | .float64 => float64.1⟩

def table : Table :=
  ⟨values.2,fun
    | .int8 => int8.2
    | .uint8 => uint8.2
    | .clamped => clamped.2
    | .int16 => int16.2
    | .uint16 => uint16.2
    | .int32 => int32.2
    | .uint32 => uint32.2
    | .float16 => float16.2
    | .float32 => float32.2
    | .float64 => float64.2⟩

elab "byteSuffix%" index:num file:str : term => do
  let s ← IO.FS.readFile file.getString
  let lines := s.splitOn "\n"
  let some f := fields[index.getNat-1]? | throwError "unknown field"
  let n := lines.findIdx (fun x => x.startsWith ("    " ++ f.name ++ ": ["))
  return Lean.toExpr (String.intercalate "\n" (lines.drop n))

private def suffix1 : String := byteSuffix% 1 "byteConversionValues.js"
private def suffix4 : String := byteSuffix% 4 "byteConversionValues.js"
private def suffix7 : String := byteSuffix% 7 "byteConversionValues.js"

private theorem join0 : source =
    raw.values ++ ("\n" ++
    (suffix1)) := by kernel_rfl

private theorem join1 : suffix1 =
    raw.expected .int8 ++ ("\n" ++
    (raw.expected .uint8 ++ ("\n" ++
    (raw.expected .clamped ++ ("\n" ++
    (suffix4)))))) := by kernel_rfl

private theorem join4 : suffix4 =
    raw.expected .int16 ++ ("\n" ++
    (raw.expected .uint16 ++ ("\n" ++
    (raw.expected .int32 ++ ("\n" ++
    (suffix7)))))) := by kernel_rfl

private theorem join7 : suffix7 =
    raw.expected .uint32 ++ ("\n" ++
    (raw.expected .float16 ++ ("\n" ++
    (raw.expected .float32 ++ ("\n" ++
    (raw.expected .float64)))))) := by kernel_rfl

private theorem bound : source = join raw := by
  rw [join0,join1,join4,join7]
  rfl

private theorem inputs : parse none raw.values = some table.values := by kernel_rfl

private theorem columns (f : Field) :
    parse (some f) (raw.expected f) = some (table.expected f) := by
  cases f <;> kernel_rfl

theorem parsed : Parsed source table := ⟨raw,bound,inputs,columns⟩

private theorem aligned (f : Field) :
    check f table.values (table.expected f) = true := by
  cases f <;> kernel_rfl

private theorem bigInt64 : table.values.all big = true := by kernel_rfl

theorem valid : Valid table :=
  Valid.ofChecks (by kernel_rfl) aligned bigInt64

theorem verified : ∃ t, Parsed source t ∧ Valid t :=
  ⟨table,parsed,valid⟩

end JsProof.Test262.ByteConversionValues

#print axioms JsProof.Test262.ByteConversionValues.verified
#eval IO.println ("source " ++ (Lean.Json.str JsProof.Test262.ByteConversionValues.source).compress)

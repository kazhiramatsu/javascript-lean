import Test262DataViewNumericScan
import ObjectBufferCodec

/-! A closed reader for the pinned byteConversionValues.js harness.
Each array is checked independently. The intervening LF is part of
the reconstructed input, so a line comment cannot hide the next
column. Names and punctuation are part of the grammar. A value is
one numeric literal, NaN, Infinity or undefined. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.ByteConversions
open Values Objects.DataViews

inductive Field where
  | int8 | uint8 | clamped | int16 | uint16 | int32 | uint32
  | float16 | float32 | float64
  deriving Repr, DecidableEq, Lean.ToExpr

def Field.name : Field → String
  | .int8 => "Int8"
  | .uint8 => "Uint8"
  | .clamped => "Uint8Clamped"
  | .int16 => "Int16"
  | .uint16 => "Uint16"
  | .int32 => "Int32"
  | .uint32 => "Uint32"
  | .float16 => "Float16"
  | .float32 => "Float32"
  | .float64 => "Float64"

def Field.format : Field → Format
  | .int8 => .int8
  | .uint8 | .clamped => .uint8
  | .int16 => .int16
  | .uint16 => .uint16
  | .int32 => .int32
  | .uint32 => .uint32
  | .float16 => .float16
  | .float32 => .float32
  | .float64 => .float64

def fields : List Field :=
  [.int8,.uint8,.clamped,.int16,.uint16,.int32,.uint32,.float16,.float32,.float64]

structure Layout (α : Type) where
  values : α
  expected : Field → α

abbrev Column := List Datum
abbrev Table := Layout Column
abbrev Raw := Layout String

-- Right association avoids rebuilding long prefixes in the kernel.
def join (raw : Raw) : String :=
  let line := fun (x y : String) => x ++ ("\n" ++ y)
  line raw.values $
  line (raw.expected .int8) $
  line (raw.expected .uint8) $
  line (raw.expected .clamped) $
  line (raw.expected .int16) $
  line (raw.expected .uint16) $
  line (raw.expected .int32) $
  line (raw.expected .uint32) $
  line (raw.expected .float16) $
  line (raw.expected .float32) (raw.expected .float64)

namespace Parser
abbrev Tokens := List Lex.Kind

def start : Option Field → Tokens → Option Tokens
  | none,.word "var" :: .word "byteConversionValues" :: .gt :: .lc ::
    .word "values" :: .colon :: .lb :: xs => some xs
  | some f,.word name :: .colon :: .lb :: xs => if name = f.name then some xs else none
  | _,_ => none

def stop : Option Field → Tokens → Bool
  | none,[.rb,.comma,.word "expected",.colon,.lc] => true
  | some .float64,[.rb,.rc,.rc,.semi] => true
  | some f,[.rb,.comma] => decide (f ≠ .float64)
  | _,_ => false

def value (negative : Bool) : Tokens → Option (Datum × Tokens)
  | .decimal n :: xs =>
    if n < 10^20 then some ((ArrayScripts.Constant.whole negative n).value,xs) else none
  | .fraction c e :: xs => do
    return (.number (← Decimal.ofParts negative c e),xs)
  | .word "NaN" :: xs => some (.number .nan,xs)
  | .word "Infinity" :: xs => some ((ArrayScripts.Constant.infinity negative).value,xs)
  | _ => none

def element : Tokens → Option (Datum × Tokens)
  | .word "undefined" :: xs => some (.undef,xs)
  | .sign true :: xs => value true xs
  | xs => value false xs

def array (f : Option Field) : Nat → Tokens → Option Column
  | 0,_ => none
  | n+1,ts => do
    let (v,xs) ← element ts
    match xs with
    | .comma :: rest => return v :: (← array f n rest)
    | _ =>
      guard (stop f xs)
      return [v]

end Parser

def parse (f : Option Field) (source : String) : Option Column := do
  let ts ← DataViewNumericScan.initial source.utf8ByteSize source
  let vs ← Parser.start f (ts.map Lex.Token.kind)
  Parser.array f vs.length vs

def Parsed (source : String) (t : Table) : Prop :=
  ∃ raw, source = join raw ∧ parse none raw.values = some t.values ∧
    ∀ f, parse (some f) (raw.expected f) = some (t.expected f)

theorem header_closed (f : Field) (word : String) (xs : Parser.Tokens) :
    Parser.start (some f) (.word word :: .colon :: .lb :: xs) = some xs ↔ word = f.name := by
  rw [Parser.start]
  split
  · next eq => exact ⟨fun _ => eq,fun _ => rfl⟩
  · next ne => exact ⟨(fun eq => by cases eq),fun eq => False.elim (ne eq)⟩

end JsProof.Test262.ByteConversions

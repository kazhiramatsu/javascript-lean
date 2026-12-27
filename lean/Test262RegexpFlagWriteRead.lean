import Test262RegexpFlagWriteRun
import Test262RegexpFlagDescriptorInput

/-! All three aliases must be distinct. The same nonempty property
name must occur in each observation and in both helper name arguments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14500

namespace JsProof.Test262.RegexpFlagWrite
abbrev lexAll := RegexpTermScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)
open Objects.RegExpFlags (Flag)

def setup : Reader (String × Flag × Bool)
  | .word "var" :: .word alias :: .gt :: .word "RegExp" :: .dot :: .word "prototype" ::
      .semi :: ts => do
    guard (Realm.scriptIdentifier alias)
    let ((.flag f,yes),rest) ← RegexpFlagDescriptor.Parser.test alias "hasOwnProperty" ts | none
    return ((alias,f,yes),rest)
  | _ => none

def helper (name : String) (f : Flag) : Reader (Bool × Values.Datum)
  | .word label :: .lp :: .word receiver :: .comma :: .text field :: .comma ::
      .text verify :: .comma :: ts => do
    guard (label = "verifyWritable" ∨ label = "verifyNotWritable")
    guard (name = receiver ∧ field = Assignments.ascii f.spelling ∧ verify = field)
    let (trial,.rp :: .semi :: rest) ← BoxedMethod.Parser.literal ts | none
    return ((label == "verifyWritable",trial),rest)
  | _ => none

def expected (saved : String) : Reader (Option Bool) := fun ts => do
  if let .word name :: tail := ts then
    if name = saved then return (none,tail)
  let (b,tail) ← SymbolDescriptor.Parser.flag ts
  return (some b,tail)

def read (ts : Tokens) : Option Program := do
  let ((alias,f,yes),.word "var" :: .word sample :: .gt :: xs) ← setup ts | none
  guard (Realm.scriptIdentifier sample && sample != alias)
  let (rx,.semi :: .word "var" :: .word saved :: .gt :: .word first ::
      .dot :: .word property :: .semi :: more) ← RegexpTerm.token xs | none
  guard (Realm.scriptIdentifier saved && saved != alias && saved != sample)
  guard (first = sample ∧ property = f.spelling)
  let ((writable,trial),.word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word second :: .dot :: .word checkKey :: .comma :: rest) ← helper sample f more | none
  guard (second = sample ∧ checkKey = property)
  let (v,tail) ← expected saved rest
  let [] ← close none tail | none
  return ⟨f,yes,rx,writable,trial,v⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map (·.kind))

end JsProof.Test262.RegexpFlagWrite

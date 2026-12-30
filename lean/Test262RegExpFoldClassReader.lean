import ObjectRegExpCaseClass
import ObjectRegExpCharacterValue
import Test262RegExpUnicodeRows

/-! One case-insensitive Unicode character, word escape or singleton
class, including both levels of complement. Only direct literal
RegExp calls and fresh literal subjects are read. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpFoldClass
open Objects
open Values (Text)
open RegExpSimple (Edition Atom)
open RegExpUnicodeRows (Query Checked)
open TypedArrayBrands (Tokens Reader)

abbrev lexAll := RegExpUnicodeScan.lexAll

def atom (inside : Bool) : Text → Option (RegExpSimple.Spec × Text)
  | 92 :: 119 :: tail => some (⟨.word,false⟩,tail)
  | 92 :: 87 :: tail => some (⟨.word,true⟩,tail)
  | xs => do
    let (c,tail) ← RegExpCharacter.read inside xs
    guard (c < 0x110000)
    return (⟨.literal c,false⟩,tail)

def term : Text → Option RegExpSimple.Spec
  | 91 :: 94 :: tail => do
    let (s,[93]) ← atom true tail | none
    return s.negated
  | 91 :: tail => do
    let (s,[93]) ← atom true tail | none
    return s
  | xs => do
    let (s,[]) ← atom false xs | none
    return s

structure Pattern where
  source : Text
  flags : Text
  deriving Lean.ToExpr

def Pattern.accepted (p : Pattern) :=
  decide (p.flags = [105,117] ∨ p.flags = [117,105]) && RegExpUnicode.checked p.source

def Pattern.read (source : String) : Option Pattern := do
  let '/' :: cs := bytes source | none
  let (.literal raw fs,[]) ← RegExpSetScan.pattern false [] cs | none
  guard (Pattern.accepted ⟨raw,fs⟩ && (term raw).isSome)
  return ⟨raw,fs⟩

structure Group where
  pattern : Pattern
  query : Query
  deriving Lean.ToExpr

abbrev Program := List Group

def groups : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,ts => do
    let ((source,q),tail) ← RegExpUnicodeRows.row ts
    return ⟨← Pattern.read source,q⟩ :: (← groups n tail)
  | 0,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (!ts.isEmpty)
  groups 64 (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpFoldClass

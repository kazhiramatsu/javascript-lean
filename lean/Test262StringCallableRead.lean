import Test262StringCallableRun

/-! Resolve counters before translating them to the two internal
slots. Require the descriptor target and the argument to be the same
declared function, and check all three terminal observations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.StringCallable
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)
open Values (Text)

structure Names where
  calls : String
  fn : String
  poisoned : String

def body (name : String) : Reader StringCast.Exit
  | .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (⟨some seen,e⟩,tail) ← StringCast.Parser.method {counters := [name]} xs | none
    guard (seen = name)
    return (e,tail)
  | _ => none

def callback : Reader (Names × Text)
  | .word "var" :: .word calls :: .gt :: .decimal 0 :: .semi ::
      .word "var" :: .word fn :: .gt :: xs => do
    let (.value (.text s),.semi :: .word "var" :: .word poisoned :: .gt ::
      .decimal 0 :: .semi :: tail) ← body calls xs | none
    return ((⟨calls,fn,poisoned⟩,s),tail)
  | _ => none

def descriptor (names : Names) : Reader Text
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word target ::
      .comma :: .text prop :: .comma :: .lc :: .word "value" :: .colon :: xs => do
    guard (target = names.fn ∧ prop = Assignments.ascii "toString")
    let (.message reason,.rc :: .rp :: .semi :: tail) ← body names.poisoned xs | none
    return (reason,tail)
  | _ => none

def count (name : String) : Reader Nat
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word id ::
      .comma :: .decimal n :: xs => do
    guard (id = name ∧ n ≤ 9007199254740991)
    return (n,← close none xs)
  | _ => none

def finish (n : Names) (b : Body) : Tokens → Option Program
  | .word "var" :: .word name :: .gt :: .text s :: .dot :: .word method ::
      .lp :: .text q :: .comma :: .word fn :: .rp :: .semi :: xs => do
    guard (StringHook.Parser.fresh [n.calls,n.fn,n.poisoned,name] && fn == n.fn)
    let (calls,tail) ← count n.calls xs
    let (poisoned,.word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word id :: .comma :: .text expected :: rest) ← count n.poisoned tail | none
    guard (name = id)
    let [] ← close none rest | none
    return ⟨← StringReplace.method method,s,q,b,calls,poisoned,expected⟩
  | _ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let ((names,s),xs) ← Parser.callback (StringScripts.Parser.kinds false ts)
  let (reason,rest) ← Parser.descriptor names xs
  Parser.finish names ⟨s,reason⟩ rest

end JsProof.Test262.StringCallable

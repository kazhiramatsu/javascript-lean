import Test262RegExpPropertiesRun
import Test262RegExpIdentityInput
import Test262RegExpGuardScan

/-! Namespace and receiver checks are shared by the presence,
visibility and descriptor extraction readers. The counter is a
different binding from the loop variable. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpProperties.Parser
open TypedArrayBrands (Tokens Reader)
open BigIntMethod.Parser (close)

def free (used : List String) :=
  RegExpIdentity.Parser.localName ("Object" :: "RegExp" :: "Symbol" ::
    "assert" :: "Test262Error" :: "__proto__" :: used)

def done (ts : Tokens) := (close none ts).any List.isEmpty

def predicate (method : String) : Reader Bool
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "RegExp" ::
      .dot :: .word got :: .lp :: .text s :: .rp :: .comma :: .word value :: ts => do
    guard (method = got && s = name && (value == "true" || value == "false"))
    return (value == "true",← close none ts)
  | _ => none

def loop (own visible : Bool) : Tokens → Option Program
  | .word "var" :: .word count :: .gt :: .decimal n :: .semi ::
      .word "for" :: .lp :: .word "var" :: .word prop :: .word "in" :: .word "RegExp" ::
      .rp :: .lc :: .word "if" :: .lp :: .word ref :: .equal true false :: .text s ::
      .rp :: .lc :: .word inc :: .question :: .semi :: .rc :: .rc ::
      .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word final :: .comma ::
      .decimal expected :: ts => do
    guard (free [] count && free [count] prop && ref = prop && s = name)
    guard (inc = count && final = count && n ≤ 255 && expected ≤ 255 && done ts)
    return .loop own visible n expected
  | _ => none

def species : Tokens → Option Program
  | .word "var" :: .word obj :: .gt :: .lc :: .rc :: .semi ::
      .word "var" :: .word fn :: .gt :: .word "Object" :: .dot ::
      .word "getOwnPropertyDescriptor" :: .lp :: .word "RegExp" :: .comma ::
      .word "Symbol" :: .dot :: .word "species" :: .rp :: .dot :: .word "get" :: .semi ::
      .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word ref ::
      .dot :: .word "call" :: .lp :: .word receiver :: .rp :: .comma :: .word result :: ts => do
    guard (free [] obj && free [obj] fn && ref = fn && receiver = obj)
    guard ((result == obj || result == fn) && done ts)
    return .getter (result == obj)
  | _ => none

end JsProof.Test262.RegExpProperties.Parser

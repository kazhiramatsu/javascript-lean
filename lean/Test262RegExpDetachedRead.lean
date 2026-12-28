import Test262RegExpDetachedRun
import Test262GlobalNames

/-! A Script poisons source and/or flags on the global object,
extracts the intrinsic toString method and checks a call with a
non-object receiver. A var named toString shadows the inherited
method. Reserved names and writes to that var via aliases fail. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpDetached
abbrev lexAll := RegExpScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)
open Values (Text)
open BigIntMethod.Parser (blockEnd close)

def supported (s : Text) :=
  decide (Objects.Key.string s = Objects.RegExpConstructor.sourceKey ∨
    Objects.Key.string s = Objects.Strings.Protocol.flags)

def fields : Reader (List Text)
  | .lb :: .text s :: .rb :: xs => do
    guard (supported s)
    return ([s],xs)
  | .lb :: .text s :: .comma :: .text t :: .rb :: xs => do
    guard (supported s && supported t && decide (s ≠ t))
    return ([s,t],xs)
  | _ => none

def callback : Reader (String × Text)
  | .dot :: .word "forEach" :: .lp :: .word "function" :: .lp :: .word k :: .rp :: .lc ::
      .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word "this" :: .comma ::
      .word ref :: .comma :: .lc :: .word "get" :: .colon :: .word "function" ::
      .lp :: .rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" :: .lp ::
      .word actual :: .sign false :: .text message :: .rp :: xs => do
    guard (Realm.scriptIdentifier k)
    guard (k = ref ∧ k = actual)
    let rest ← blockEnd xs
    let tail := match rest with | .comma :: more => more | _ => rest
    let .rc :: .rp :: next := tail | none
    let .comma :: .word "this" :: .rp :: .semi :: after ← blockEnd next | none
    return ((k,message),after)
  | _ => none

def call : Reader Call
  | .lp :: .rp :: xs => some (.bare,xs)
  | .dot :: .word "call" :: .lp :: .rp :: xs => some (.via .undef,xs)
  | .dot :: .word "call" :: .lp :: .word "null" :: .rp :: xs => some (.via .null,xs)
  | .dot :: .word "call" :: .lp :: .word "false" :: .rp :: xs => some (.via (.flag false),xs)
  | .dot :: .word "call" :: .lp :: .word "true" :: .rp :: xs => some (.via (.flag true),xs)
  | .dot :: .word "call" :: .lp :: .text s :: .rp :: xs => some (.via (.text s),xs)
  | _ => none

def assertion (ss : List Text) : Tokens → Option (String × Call × Bool)
  | .word "var" :: .word alias :: .gt :: .word "RegExp" :: .dot :: .word "prototype" ::
      .dot :: .word "toString" :: .semi :: .word "assert" :: .dot :: .word "throws" ::
      .lp :: .word name :: .comma :: .word "function" :: .lp :: .rp :: .lc ::
      .word ref :: xs => do
    guard (alias == "toString" || Realm.scriptIdentifier alias)
    guard (alias == ref && !ss.any (fun s => decide (s = (bytes alias).map Char.toNat)))
    guard (name = "TypeError" ∨ name = "RangeError")
    let (site,tail) ← call xs
    let [] ← close none (← blockEnd tail) | none
    return (alias,site,name == "TypeError")
  | _ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let (ss,xs) ← Parser.fields (ts.map Lex.Token.kind)
  let ((k,message),rest) ← Parser.callback xs
  let (alias,site,typeError) ← Parser.assertion ss rest
  return ⟨ss,k,message,alias,site,typeError⟩

end JsProof.Test262.RegExpDetached

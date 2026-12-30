import Test262RegExpPrototypeForeignDispatch
import Test262TypedArrayConversionScan

/-! One local function and one fresh realm. All identifier references
are checked, including the right operand of the short-circuit. The
loop source is a dense, nonempty string array with no iterator hooks. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpPrototypeForeign
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpFlags (Flag)
open RegExpDisplay (Render)
open IntrinsicOwn (Reads)

structure Program where
  names : List Text
  kind : Text
  caught : Bool
  flags : Text
  result : Text
  deriving Repr, Lean.ToExpr

def fresh : List String → Bool
  | [] => true
  | s :: ss => Realm.scriptIdentifier s && !ss.contains s && fresh ss

def labels : Reader (List Text)
  | .text s :: .rb :: .rp :: .lc :: rest => some ([s],rest)
  | .text s :: .comma :: rest => do
    let (ss,tail) ← labels rest
    return (s :: ss,tail)
  | _ => none

def descriptor : Reader (String × Lex.Kind)
  | .word "let" :: .word id :: .gt :: .word "Object" :: .dot ::
    .word "getOwnPropertyDescriptor" :: .lp :: .word "RegExp" :: .dot ::
    .word "prototype" :: .comma :: arg :: .rp :: .dot :: .word "get" :: .semi :: rest =>
    some ((id,arg),rest)
  | _ => none

def operand (name : String) : Tokens → Option Tokens
  | .dot :: .word "call" :: .lp :: .word x :: .dot :: .word "prototype" :: .rp :: rest => do
    guard (x = name)
    return rest
  | _ => none

def inspect (fn rx : String) : Reader (Text × String × String)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "typeof" :: .word f :: .comma ::
    .text tag :: .rp :: .semi :: .word "let" :: .word ex :: .semi ::
    .word "try" :: .lc :: .word g :: rest => do
    guard (f = fn ∧ g = fn)
    let .semi :: .rc :: .word "catch" :: .lp :: .word e :: .rp :: .lc ::
        .word x :: .gt :: .word y :: .semi :: .rc :: tail ← operand rx rest | none
    guard (x = ex ∧ y = e)
    return ((tag,ex,e),tail)
  | _ => none

def eitherType (ex gl : String) : Reader Bool
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word x :: .word "instanceof" ::
    .word "TypeError" :: .logical .orOp :: .word y :: .word "instanceof" :: .word realm ::
    .dot :: .word "TypeError" :: .comma :: .word b :: .rp :: .semi :: .rc :: rest => do
    guard (x = ex ∧ y = ex ∧ realm = gl)
    guard (b = "true" ∨ b = "false")
    return (b == "true",rest)
  | _ => none

def headCall : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: tail => some tail
  | _ => none

def endCall (rx : String) (tokens : Tokens) : Option (Text × Tokens) := do
  let .comma :: .text expected :: .rp :: .semi :: rest ← operand rx tokens | none
  return (expected,rest)

def finish (fn : String) : Tokens → Bool
  | [.rc,.word name,.lp,.word "$262",.dot,.word "createRealm",.lp,.rp,.dot,.word "global",.rp,.semi] =>
    name == fn
  | _ => false

def body : Tokens → Option Program
  | .word "function" :: .word fn :: .lp :: .word gl :: .rp :: .lc :: .word "var" :: .word rx ::
    .gt :: .word init :: .dot :: .word "RegExp" :: .semi :: .word "for" :: .lp ::
    .word "let" :: .word field :: .word "of" :: .lb :: rest => do
    guard (init = gl)
    let (names,ts) ← labels rest
    let ((g,.word x),ts) ← descriptor ts | none
    guard (field = x)
    let ((kind,ex,e),ts) ← inspect g rx ts
    let (b,ts) ← eitherType ex gl ts
    let ((flags,.text keyName),ts) ← descriptor ts | none
    guard (keyName = Assignments.ascii "flags")
    guard (fresh [fn,gl,rx,field,g,ex,e,flags])
    let .word f :: ts ← headCall ts | none
    guard (f = flags)
    let (value,ts) ← endCall rx ts
    let .word "RegExp" :: .dot :: .word "prototype" :: .dot :: .word "toString" :: ts ←
      headCall ts | none
    let (result,tail) ← endCall rx ts
    guard (finish fn tail)
    return ⟨names,kind,b,value,result⟩
  | _ => none

abbrev lexAll := TypedArrayConversionScan.lexAll
def parse (ts : Lex.Tokens) := body (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpPrototypeForeign

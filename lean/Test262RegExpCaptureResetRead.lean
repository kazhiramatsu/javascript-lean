import Test262RegExpCaptureResetRun
import Test262GlobalNames
import Test262RegExpUnicodeScan

/-! Three distinct Script vars, an exec call on a single unflagged
ASCII literal, a dense comparison array and two explicit SameValue
checks. Numeric backreferences must name a declared capture. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpCaptureReset
open Objects
open Values (Text Datum Number)
open StringScripts (World getter)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpExecArguments (read Saw saw)
open TypedArrayBrands (Tokens Reader)

abbrev lexAll := RegExpUnicodeScan.lexAll

def safe (s : String) := Realm.scriptIdentifier s &&
  !["assert","arguments","eval","undefined"].contains s

def part : Reader Datum
  | .text s :: ts => some (.text s,ts)
  | .word "undefined" :: ts => some (.undef,ts)
  | _ => none

def list : Nat → List Datum → Reader (List Datum)
  | 0,_,_ => none
  | n+1,rev,ts => do
    let (cell,tail) ← part ts
    match tail with
    | .rb :: xs => return ((cell :: rev).reverse,xs)
    | .comma :: xs => list n (cell :: rev) xs
    | _ => none

def allowed : List Char → Bool
  | [] => true
  | '\\' :: c :: xs => decide ('1' ≤ c ∧ c ≤ '9') && allowed xs
  | c :: xs =>
    (decide ('a' ≤ c ∧ c ≤ 'z' ∨ 'A' ≤ c ∧ c ≤ 'Z' ∨ '0' ≤ c ∧ c ≤ '9') ||
      (bytes "/(){}?:^$|+*,.").contains c) && allowed xs

def readScript (ts : Tokens) : Option Program := do
  let .word "var" :: .word re :: .gt :: .word source :: .semi ::
    .word "var" :: .word str :: .gt :: .text subject :: .semi ::
    .word "var" :: .word out :: .gt :: .word receiver :: .dot :: .word "exec" ::
    .lp :: .word arg :: .rp :: .semi :: rest := ts | none
  guard (safe re && safe str && safe out && re != str && re != out && str != out &&
    re == receiver && arg == str && allowed (bytes source))
  let rx ← RegExpContext.literal source
  guard rx.flags.isEmpty
  let .word "assert" :: .dot :: .word "compareArray" :: .lp :: .word first ::
    .comma :: .lb :: xs := rest | none
  let (cells,.rp :: .semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp ::
    .word second :: .dot :: .word "index" :: .comma :: .decimal index :: .rp :: .semi ::
    .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word third :: .dot ::
    .word "input" :: .comma :: .word inputName :: .rp :: [.semi]) ← list 16 [] xs | none
  guard (out == first && out == second && out == third && str == inputName &&
    decide (index ≤ 2^53))
  return ⟨re,str,out,source,subject,cells,index⟩

def parse (ts : Lex.Tokens) := readScript (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpCaptureReset

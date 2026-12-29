import Test262EnumerateTrapMissingRun

/-! The single-string list is closed over by ownKeys. Its binding
must differ from those for the target and every observation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EnumerateTrapMissing
open DescriptorScripts (localName ordinaryName)
open DescriptorScripts.Parser (Tokens Reader)

abbrev lexAll := SearchScripts.lexAll

def names : List String → Bool
  | [] => true
  | x::xs => localName x && x != "allowProxyTraps" && !xs.contains x && names xs

def flag : Reader Bool
  | .word "true" :: xs => some (true,xs)
  | .word "false" :: xs => some (false,xs)
  | _ => none

def start : Reader (String × Values.Text × String × String)
  | .word "var" :: .word key :: .gt :: .text value :: .semi ::
    .word "var" :: .word list :: .gt :: .lb :: .word item :: .rb :: .semi ::
    .word "var" :: .word handler :: .gt :: .word "allowProxyTraps" :: .lp :: .lc :: xs => do
    guard (key == item && ordinaryName value)
    return ((key,value,list,handler),xs)
  | _ => none

def methods (list handler : String) : Reader (String × String)
  | .word "getOwnPropertyDescriptor" :: .colon :: .word "function" :: .lp :: .rp ::
    .lc :: .rc :: .comma :: .word "ownKeys" :: .colon :: .word "function" ::
    .lp :: .rp :: .lc :: .word "return" :: .word item :: .semi :: .rc :: .rc :: .rp ::
    .semi :: .word "var" :: .word proxy :: .gt :: .word "new" :: .word "Proxy" ::
    .lp :: .lc :: .rc :: .comma :: .word table :: .rp :: .semi :: .word "var" ::
    .word result :: .gt :: .word "Reflect" :: .dot :: .word "ownKeys" :: .lp ::
    .word receiver :: .rp :: .semi :: xs => do
    guard (item == list && handler == table && receiver == proxy)
    return ((proxy,result),xs)
  | _ => none

def endCall : Tokens → Option Tokens
  | .comma :: .text _ :: .rp :: .semi :: tail | .rp :: .semi :: tail => some tail
  | _ => none

def assertion : Reader Bool
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: tail => some (false,tail)
  | .word "assert" :: .dot :: .word "notSameValue" :: .lp :: tail => some (true,tail)
  | _ => none

def arrayChecks (list result : String) (ts : Tokens) : Option (Bool × Bool × Tokens) := do
  let (different,.word a :: .comma :: .word b :: xs) ← assertion ts | none
  guard (a == result && b == list)
  let (false,.word "Array" :: .dot :: .word "isArray" :: .lp :: .word target ::
    .rp :: .comma :: xs) ← assertion (← endCall xs) | none
  guard (target == result)
  let (branded,xs) ← flag xs
  let (false,.word left :: .dot :: .word "length" :: .comma :: .word right ::
    .dot :: .word "length" :: xs) ← assertion (← endCall xs) | none
  guard (left == result && right == list)
  let (false,.word first :: .lb :: .decimal 0 :: .rb :: .comma :: .word second ::
    .lb :: .decimal 0 :: .rb :: xs) ← assertion (← endCall xs) | none
  guard (first == result && second == list)
  return (different,branded,← endCall xs)

def single (proxy key : String) : Reader (String × Bool)
  | .word "var" :: .word desc :: .gt :: .word "Object" :: .dot ::
    .word "getOwnPropertyDescriptor" :: .lp :: .word x :: .comma :: .word y ::
    .rp :: .semi :: ts => do
    guard (proxy == x && key == y)
    let (neg,.word d :: .comma :: .word "undefined" :: rest) ← assertion ts | none
    guard (d == desc)
    return ((desc,!neg),← endCall rest)
  | _ => none

def mapped (proxy key : String) : Tokens → Option (String × Bool)
  | .word "var" :: .word map :: .gt :: .word "Object" :: .dot ::
    .word "getOwnPropertyDescriptors" :: .lp :: .word x :: .rp :: .semi :: ts => do
    let (false,.word k :: .word "in" :: .word m :: .comma :: rest) ← assertion ts | none
    guard (x == proxy && k == key && m == map)
    let (present,tail) ← flag rest
    let [] ← endCall tail | none
    return (map,present)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (DescriptorScripts.contiguous ts)
  let ((key,text,list,handler),ts) ← start (ts.map Lex.Token.kind)
  let ((proxy,array),ts) ← methods list handler ts
  let (different,branded,ts) ← arrayChecks list array ts
  let ((desc,absent),ts) ← single proxy key ts
  let (map,present) ← mapped proxy key ts
  guard (names [key,list,handler,proxy,array,desc,map])
  return [⟨text,different,branded,absent,present⟩]

end JsProof.Test262.EnumerateTrapMissing

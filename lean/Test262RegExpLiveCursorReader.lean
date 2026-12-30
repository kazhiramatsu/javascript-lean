import Test262RegExpLiveCursorRun

/-! Read a closed conversion hook and direct symbol call. Receiver
names must agree, and the captured name may not be shadowed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLiveCursor
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)

def safe (bound : List String) (s : String) := RegExpStrictReset.safe ("Symbol"::bound) s

def simple : Text → Bool
  | [n] => 97 ≤ n && n ≤ 122 || 65 ≤ n && n ≤ 90 || 48 ≤ n && n ≤ 57
  | _ => false

def outer (f : Text) := f.isEmpty || f == [121]
def inner (f : Text) := outer f || f == [103] || f == [121,103] || f == [103,121]

def constructExpr : Reader (String × Text)
  | .word "var" :: .word r :: .gt :: .word "new" :: .word "RegExp" :: .lp ::
    .text s :: .comma :: rest => do
    guard (simple s)
    return ((r,s),rest)
  | _ => none

def property (r : String) : Reader Unit
  | .word recv :: .dot :: .word "lastIndex" :: .gt :: .lc :: .word "valueOf" :: .lp ::
    .rp :: .lc :: .word target :: .dot :: .word "compile" :: .lp :: rest => do
    guard (r = recv ∧ r = target)
    return ((),rest)
  | _ => none

def afterCall (r : String) : Reader (Option Nat)
  | .word v :: .dot :: .word "lastIndex" :: .gt :: .decimal n :: .semi :: tail => do
    guard (r = v ∧ n ≤ 9007199254740991)
    return (some n,tail)
  | tail => some (none,tail)

def hook (r : String) (ts : Tokens) : Option (Body × Tokens) := do
  let ((),.text s :: rest) ← property r ts | none
  let (f,.semi :: rest) ← RegExpRecompile.Parser.flags rest | none
  guard (simple s && inner (f.getD []))
  let (u,.word "return" :: .decimal n :: .semi :: .rc :: .rc :: .semi :: tail)
    ← afterCall r rest | none
  guard (n ≤ 9007199254740991)
  return (⟨s,f,u,n⟩,tail)

def application (r : String) : Reader (Text × Method)
  | .word id :: .lb :: .word "Symbol" :: .dot :: .word "match" :: .rb :: .lp ::
    .text s :: .rp :: .semi :: tail => do
    guard (r = id)
    return ((s,.matches),tail)
  | .word id :: .lb :: .word "Symbol" :: .dot :: .word "replace" :: .rb :: .lp ::
    .text s :: .comma :: .text t :: .rp :: .semi :: tail => do
    guard (r = id)
    return ((s,.replace t),tail)
  | _ => none

def assertion (name : String) : Reader Unit
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word id :: ts => do
    guard (name = id)
    return ((),ts)
  | _ => none

def expected : Method → Reader Goal
  | .matches,.word "!==" :: .word "null" :: .comma :: .word b :: .rp :: .semi :: ts => do
    guard (b = "true" ∨ b = "false")
    return (.present (b == "true"),ts)
  | .replace _,.comma :: .text s :: .rp :: .semi :: ts => some (.equal s,ts)
  | _,_ => none

def repeated (flag : String) (ts : Tokens) : Option ((Names × Row) × Tokens) := do
  let ((r,pattern),.word id :: .rp :: .semi :: rest) ← constructExpr ts | none
  guard (flag = id ∧ safe [flag] r = true)
  let (b,.word "var" :: .word target :: .gt :: rest) ← hook r rest | none
  guard (safe [flag,r] target)
  let ((s,k),rest) ← application r rest
  let (_,rest) ← assertion target rest
  let (g,.rc :: tail) ← expected k rest | none
  return ((⟨flag,r,target⟩,⟨pattern,b,s,k,g⟩),tail)

def direct (name : String) (ts : Tokens) : Option ((Text × Row) × Tokens) := do
  let ((r,pattern),.text f :: .rp :: .semi :: rest) ← constructExpr ts | none
  guard (r = name ∧ outer f = true)
  let (b,rest) ← hook name rest
  let ((s,k),rest) ← application name rest
  let ((),.dot :: .word "lastIndex" :: .comma :: .decimal n :: .rp :: .semi :: tail)
    ← assertion name rest | none
  guard (n ≤ 9007199254740991)
  return ((f,⟨pattern,b,s,k,.index n⟩),tail)

end JsProof.Test262.RegExpLiveCursor

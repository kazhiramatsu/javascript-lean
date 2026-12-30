import Test262StringThisFailureCall
import Test262StringThisFailureScan

/-! Two fresh functions with loop-local name, flag and message
bindings. The complete backtick tokens include the exact interpolation
identifiers. A missing semicolon after the string array requires ASI. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.StringThisFailure
open Objects
open Values (Text Number)
open StringScripts (World State proto getter)
open PrimitiveHome (key)
open TypedArrayBrands (Tokens Reader)

structure Program where
  failures : List Text
  wanted : Text
  listed : Bool
  ordinary : Bool
  symbol : Bool
  deriving Repr, Lean.ToExpr

def lines : Lex.Tokens → Bool
  | [] => true
  | a::rest =>
    let validLine := match a.kind,rest with
      | .rb,t::_ => match t.kind with | .word "var" => t.line | _ => true
      | _,_ => true
    validLine && lines rest

def header : Reader (String × String)
  | .word "function" :: .word f :: .lp :: .word x :: .rp :: .lc :: tail => do
    guard (Realm.scriptIdentifier f && Realm.scriptIdentifier x && f != x)
    return ((f,x),tail)
  | _ => none

def invoke (fn : String) : Tokens → Option Tokens
  | .word f :: .lp :: .word a :: .rp :: .semi ::
    .word g :: .lp :: .word b :: .rp :: .semi :: tail => do
    guard (f = fn ∧ g = fn)
    guard ((a = "null" ∧ b = "undefined") ∨ (a = "undefined" ∧ b = "null"))
    return tail
  | _ => none

def labels : Reader (List Text)
  | .rb :: ts => some ([],ts)
  | .text t :: .rb :: ts => some ([t],ts)
  | .text t :: .comma :: ts => do
    let (rest,tail) ← labels ts
    return (t::rest,tail)
  | _ => none

def semi : Tokens → Tokens
  | .semi :: ts => ts
  | ts => ts

def forEach : Reader (String × String)
  | .word "var" :: .word ks :: .gt :: .word "Object" :: .dot ::
    .word "getOwnPropertyNames" :: .lp :: .word "String" :: .dot ::
    .word "prototype" :: .rp :: .semi :: .word "for" :: .lp :: .word "var" ::
    .word k :: .word "of" :: .word src :: .rp :: .lc :: ts => do
    guard (ks = src)
    return ((ks,k),ts)
  | _ => none

def callback (x : String) (k : Option String) : Tokens → Option Tokens
  | .word "String" :: .dot :: .word "prototype" :: .lb :: ts => do
    let tail ← match k,ts with
      | some name,.word id :: .rb :: rest => do guard (name = id); pure rest
      | none,.word "Symbol" :: .dot :: .word "iterator" :: .rb :: rest => some rest
      | _,_ => none
    let .dot :: .word "call" :: .lp :: .word arg :: .rp :: .comma :: rest := tail | none
    guard (arg = x)
    return rest
  | _ => none

def branch (x k : String) : Reader Text
  | .word "if" :: .lp :: .word probe :: .equal true false :: .text ctor :: .rp :: .lc ::
    .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    guard (k = probe ∧ ctor = Assignments.ascii "constructor")
    let .text v :: .rp :: .semi :: .rc :: .word "else" :: rest ← callback x (some k) ts | none
    return (v,rest)
  | _ => none

def rejected (x : String) (k : Option String) (msg : String) : Reader Bool
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word cls :: .comma ::
    .lp :: .rp :: .word "=>" :: ts => do
    guard (cls = "TypeError" ∨ cls = "RangeError")
    let .word arg :: .rp :: rest ← callback x k ts | none
    guard (arg = msg)
    let .rc :: tail := semi rest | none
    return (cls == "TypeError",tail)
  | _ => none

def flagged (x k exclusions : String) : Reader Bool
  | .word "if" :: .lp :: .word test :: .dot :: .word "includes" :: .lp ::
    .word probe :: .rp :: .rp :: .lc :: ts => do
    guard (test = exclusions ∧ probe = k)
    rejected x (some k) k ts
  | _ => none

def interpolation (x : String) (k : Option String) :=
  let pick := match k with
    | some id => ".${" ++ id ++ "}"
    | none => "[Symbol.iterator]"
  "`String.prototype" ++ pick ++ " called on incompatible ${" ++ x ++ "}`"

def fresh : List String → Bool
  | [] => true
  | x::xs => Realm.scriptIdentifier x && !xs.contains x && fresh xs

def parse (ts : Lex.Tokens) : Option Program := do
  guard (lines ts && RegExpArrowScan.permitted ts)
  let ((f,x),.word "var" :: .word fails :: .gt :: .lb :: tail) ←
    header (ts.map Lex.Token.kind) | none
  let (failures,tail) ← labels tail
  let ((ks,k),tail) ← forEach (semi tail)
  let (wanted,tail) ← branch x k tail
  let (listed,.word "else" :: .lc :: .word "var" :: .word expected :: .gt ::
      .word template :: .semi :: tail) ← flagged x k fails tail | none
  guard (fresh [f,x,fails,ks,k,expected] && template == interpolation x (some k))
  let (ordinary,.rc :: .rc :: rest) ← rejected x (some k) expected tail | none
  let ((g,y),tail) ← header (← invoke f rest)
  guard (f ≠ g)
  let (symbol,rest) ← rejected y none (interpolation y none) tail
  let [] ← invoke g rest | none
  return ⟨failures,wanted,listed,ordinary,symbol⟩

end JsProof.Test262.StringThisFailure

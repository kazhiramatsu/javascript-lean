import Test262EnumerateOrderMapRun
import Test262RegExpScan
import Test262RegExpParse

/-! Each comparison is a closed block. Fresh symbol identities are
allocated by declaration order. Descriptions do not participate in
equality and the parser resolves identifiers before computing keys. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.EnumerateOrderMap
open Objects Values DescriptorScripts
open DescriptorScripts.Parser (Reader Tokens)

abbrev lexAll := RegExpScan.lexAll
abbrev Symbols := List (String × SymbolId)

def freshName (used : List String) (name : String) := localName name && !used.contains name

def seed : Reader Bool
  | .lc :: .rc :: .semi :: ts => some (false,ts)
  | .word raw :: .semi :: ts => do
    let '/' :: '(' :: '?' :: ':' :: ')' :: '/' :: flags := bytes raw | none
    guard (RegExpSyntax.flags flags && (RegExpSyntax.literal raw).isSome)
    return (true,ts)
  | _ => none

def collect (known : List String) (syms : Symbols) : Nat → Reader (List String × Symbols)
  | n+1,.word "var" :: .word x :: .gt :: .word "Symbol" :: .lp :: xs => do
    guard (freshName known x)
    let rest ← match xs with
      | .text _ :: .rp :: .semi :: tail | .rp :: .semi :: tail => some tail
      | _ => none
    collect (x::known) ((x,known.length+1)::syms) n rest
  | _,ts => some ((known,syms),ts)

def reference (syms : Symbols) : Reader Key
  | .word x :: ts => do return (.symbol (← syms.lookup x),ts)
  | .text k :: ts => some (.string k,ts)
  | _ => none

def safe : Key → Bool
  | .symbol _ => true
  | .string k => ordinaryName k && (freshField k || k == Assignments.ascii "lastIndex")

def field (syms : Symbols) : Reader Key
  | .dot :: .word x :: ts => some (.string (Assignments.ascii x),ts)
  | .lb :: tail => do
    let (k,.rb :: ts) ← reference syms tail | none
    return (k,ts)
  | _ => none

def assignments (name : String) (syms : Symbols) :
    Nat → Reader (List (Key × DescriptorScripts.Scalar))
  | n+1, .word x :: tail => do
    if x == "Object" then return ([],.word x :: tail)
    guard (x == name)
    let (k,.gt :: more) ← field syms tail | none
    guard (safe k)
    let (v,.semi :: xs) ← SearchScripts.Parser.scalar more | none
    let (vs,rest) ← assignments name syms n xs
    return ((k,v)::vs,rest)
  | _,_ => none

def literal : DescriptorScripts.Expr → Bool
  | .literal => true
  | .field base k (.scalar _) => literal base &&
    ["value","writable","enumerable","configurable"].any (fun s => Assignments.ascii s == k)
  | _ => false

def definition (name : String) (syms : Symbols) : Reader (Key × DescriptorScripts.Expr)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word x :: .comma :: xs => do
    guard (x == name)
    let (k,.comma :: tail) ← reference syms xs | none
    let (desc,.rp :: .semi :: rest) ← Parser.expr tail | none
    guard (safe k && literal desc)
    return ((k,desc),rest)
  | _ => none

def expected (syms : Symbols) : Nat → Reader (List Key)
  | _,.rb :: xs => some ([],xs)
  | n+1,xs => do
    let (k,rest) ← reference syms xs
    match rest with
    | .rb :: ts => return ([k],ts)
    | .comma :: ts => do
      let (ks,last) ← expected syms n ts
      return (k::ks,last)
    | _ => none
  | _,_ => none

def comparison (src : String) (used : List String) (syms : Symbols) :
    Reader (String × List Key)
  | .word "var" :: .word map :: .gt :: .word "Object" :: .dot ::
    .word "getOwnPropertyDescriptors" :: .lp :: .word input :: .rp :: .semi ::
    .word "assert" :: .dot :: .word "compareArray" :: .lp :: .word "Reflect" ::
    .dot :: .word "ownKeys" :: .lp :: .word obj :: .rp :: .comma :: .lb :: xs => do
    guard (freshName used map && obj == map && input == src)
    let (ks,.rp :: .semi :: rest) ← expected syms 128 xs | none
    return ((map,ks),rest)
  | _ => none

def sequence (used : List String) : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,.word "var" :: .word src :: .gt :: rest => do
    guard (freshName used src)
    let (rx,ts) ← seed rest
    let ((known,syms),ts) ← collect (src::used) [] 128 ts
    let (writes,ts) ← assignments src syms 128 ts
    let ((k,changes),ts) ← definition src syms ts
    let ((map,ks),ts) ← comparison src known syms ts
    return ⟨rx,writes,k,changes,ks⟩ :: (← sequence (map::known) n ts)
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  let p ← sequence [] 64 (ts.map Lex.Token.kind)
  guard (!p.isEmpty)
  return p

end JsProof.Test262.EnumerateOrderMap

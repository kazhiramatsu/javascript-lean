import Test262EnumerateOwnRun
import Test262QuotedSearch

/-! Read only data definitions and effects whose receiver and property
names are represented by DescriptorScripts. An optional internal name
on an empty function expression cannot be used by its body. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.EnumerateOwn
open DescriptorScripts
open DescriptorScripts.Parser (Tokens Reader)

abbrev lexAll := QuotedSearch.lexAll

def key : Expression → Bool
  | .scalar s => match scalarValue s with
    | some (.primitive (.text n)) => ordinaryName n
    | some (.primitive (.number _)) => true
    | _ => false
  | _ => false

def path : Expression → Bool
  | .name x => localName x
  | .member base k => path base && key k
  | _ => false

def simple : Expression → Bool
  | .scalar _ | .literal => true
  | e => path e

def fields : Expression → Bool
  | .literal => true
  | .field prev name rhs => fields prev && simple rhs &&
    ["enumerable","configurable","writable","value"].any fun s => Assignments.ascii s == name
  | _ => false

def supports : DescriptorScripts.Statement → Bool
  | .declare _ (some (.instance _)) | .declare _ (some (.closure .empty)) => true
  | .declare _ (some e) => simple e
  | .act (.write base k v) => path base && key k && simple v
  | .act (.evaluate (.apply (.define false) base k attrs)) => path base && key k && fields attrs
  | _ => false

def method : String → Option Method
  | "entries" => some (.listed (.enumerable .entries))
  | "values" => some (.listed (.enumerable .values))
  | "keys" => some keys
  | "getOwnPropertyNames" => some (.listed .names)
  | "getOwnPropertyDescriptors" => some .descriptors
  | _ => none

def actual : Reader Term
  | .word "Array" :: .dot :: .word "isArray" :: .lp :: xs => do
    let (e,.rp :: rest) ← Parser.expr xs | none
    guard (path e)
    return (.array e,rest)
  | .word "Object" :: .dot :: .word "keys" :: .lp :: .word x :: .rp ::
    .dot :: .word "length" :: rest => do
    guard (localName x)
    return (.length x,rest)
  | .bang :: .bang :: xs => do
    let (e,rest) ← Parser.expr xs
    guard (path e)
    return (.plain (.negative (.negative e)),rest)
  | xs => do
    let (e,rest) ← Parser.expr xs
    guard (path e)
    return (.plain e,rest)

def finish : Tokens → Option Tokens
  | .rp :: .semi :: rest | .comma :: .text _ :: .rp :: .semi :: rest => some rest
  | _ => none

def item : Reader Item
  | .word "var" :: .word x :: .gt :: .word "function" :: .word f ::
    .lp :: .rp :: .lc :: .rc :: .semi :: rest => do
    guard (localName x && localName f)
    return (.setup (.declare x (some (.closure .empty))),rest)
  | .word "var" :: .word x :: .gt :: .word "Object" :: .dot :: .word api :: .lp ::
    .word y :: .rp :: .semi :: rest => do
    guard (localName x && localName y)
    return (.query x y (← method api),rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let (v,.comma :: tail) ← actual xs | none
    let (expected,last) ← Parser.expr tail
    guard (simple expected)
    return (.same v expected,← finish last)
  | xs => do
    let (s,rest) ← Parser.statement xs
    guard (supports s)
    return (.setup s,rest)

def sequence : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,xs => do
    let (cmd,rest) ← item xs
    return cmd :: (← sequence n rest)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (DescriptorScripts.contiguous ts)
  let p ← sequence 257 (ts.map Lex.Token.kind)
  guard (p.any fun cmd => match cmd with | .query .. => true | _ => false)
  guard (p.any fun cmd => match cmd with | .same .. => true | _ => false)
  return p

end JsProof.Test262.EnumerateOwn

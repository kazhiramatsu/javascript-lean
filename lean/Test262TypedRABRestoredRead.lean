import Test262IteratorStableSyntax

/-!
Read every bound, helper call, loop, comparison and index expression.
One interpolation with an effect-free constructor lookup is recognized
as an atomic message token. The fresh loop names are fixed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABRestored
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Atom take)
open IteratorResize.Read (nat width)

abbrev Tokens := Lex.Tokens

def message := bytes "${ctor} array fails within-bounds read`"

def punctuation (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  if c = '`' then do
    guard (cs.take message.length == message)
    return (.word "#message",1 + message.length,cs.drop message.length)
  else IteratorStable.punctuation line c cs

def scan (pos : Nat) (line : Bool) (rev : Tokens) : Nat → List Char → Option Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (stride,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+stride) (line || inside) rev n tail
  | n+1, c :: cs => do
    guard (decide (c.toNat < 128))
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,stride,tail) ← punctuation line c cs
    scan (pos+stride) false (⟨kind,pos,line⟩::rev) n tail

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  if KeyedScan.safeLines cs then
    match scan 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported resizable-array loop token"
  else reject "syntax" "unsupported Unicode line separator"

structure Program where
  length : Nat
  limit : Nat
  keep : Nat
  /-- none performs only the key tests, some v attempts ignored writes of v. -/
  write : Option Nat
  deriving Repr, Lean.ToExpr

namespace Read

def start (lo hi : Nat) : List KeyedTable.Read.Atom :=
  [.word "for",.lp,.word "let",.word "i",.eq,.decimal lo,.semi,.word "i",
    .word "<",.decimal hi,.semi,.word "++",.word "i",.rp,.lc]

def same : List KeyedTable.Read.Atom := [.word "assert",.dot,.word "sameValue",.lp]
def item : List KeyedTable.Read.Atom := [.word "array",.lb,.word "i",.rb]
def helper : List KeyedTable.Read.Atom := [.word "MayNeedBigInt",.lp,.word "array",.comma]
def ending : List KeyedTable.Read.Atom := [.rp,.semi,.rc]
def converted : List KeyedTable.Read.Atom := same ++ [.word "Convert",.lp] ++ item ++ [.rp,.comma]
def save : List KeyedTable.Read.Atom := item ++ [.eq] ++ helper
def contains : List KeyedTable.Read.Atom := [.word "i",.word "in",.word "array"]
def present (n : Nat) : List KeyedTable.Read.Atom := start 0 n ++ [.word "assert",.lp] ++ contains ++ ending
def missing (n : Nat) : List KeyedTable.Read.Atom := start 0 n ++ [.word "assert",.lp,.bang,.lp] ++
    contains ++ [.rp] ++ ending

def checks (k n : Nat) : List KeyedTable.Read.Atom :=
  start 0 k ++ same ++ item ++ [.comma] ++ helper ++ [.word "i",.rp] ++ ending ++
  start k n ++ same ++ item ++ [.comma] ++ helper ++ [.decimal 0,.rp] ++ ending

def change (ts : Tokens) : Option (Nat × Tokens) := do
  let (k,t) ← width (← take [.word "rab",.dot,.word "resize",.lp] ts)
  return (k,← take [.rp,.semi] t)

def again (m : Nat) (ts : Tokens) : Option Tokens := do
  let (k,t) ← change ts
  guard (k = m)
  return t

def keys (n m : Nat) (ts : Tokens) : Option Program := do
  let (k,t) ← change (← take (present n) ts)
  let t ← again n (← take (missing n) t)
  let t ← again m (← take (present n) t)
  let [] ← take (present n ++ [.rc]) t | none
  return ⟨n,m,k,none⟩

def cells (n m : Nat) (ts : Tokens) : Option Program := do
  let t ← take (start 0 n ++ converted ++ [.decimal 0] ++ ending) ts
  let t ← take (start 0 n ++ save ++ [.word "i"] ++ ending) t
  let t ← take (start 0 n ++ converted ++ [.word "i",.comma,.word "#message"] ++ ending) t
  let (k,t) ← change t
  let t ← take (start 0 n ++ same ++ item ++ [.comma,.word "undefined"] ++ ending) t
  let (v,t) ← nat (← take (start 0 n ++ save) t)
  let t ← again n (← take ending t)
  let t ← again m (← take (checks k n) t)
  let [] ← take (checks k n ++ [.rc]) t | none
  return ⟨n,m,k,some v⟩

end Read

def parse (t : Tokens) : Option Program := do
  let t ← take [.word "for",.lp,.word "let",.word "ctor",.word "of",.word "ctors",.rp,
    .lc,.word "const",.word "rab",.eq,.word "CreateResizableArrayBuffer",.lp] t
  let (n,t) ← width t
  let (m,t) ← width (← take [.comma] t)
  let t ← take [.rp,.semi,.word "const",.word "array",.eq,.word "new",.word "ctor",
    .lp,.word "rab",.comma,.decimal 0,.comma,.decimal n,.rp,.semi] t
  Read.keys n m t <|> Read.cells n m t
end JsProof.Test262.TypedRABRestored

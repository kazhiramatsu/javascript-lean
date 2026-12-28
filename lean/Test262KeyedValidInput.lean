import Test262KeyedValidBindings

/-!
Read complete declarations and small inert initializers. A power token
cannot span whitespace or comments. Constructor arguments are explicit,
including the object required by WeakRef and the two typed array entries.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedValid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open KeyedTable.Read (Reader take word text datum)

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '*','*'::'='::_ => none
  | '*','*'::rest => some (.word "**",2,rest)
  | _,_ => KeyedScan.atom line c cs

def scan (pos : Nat) (line : Bool) (rev : Tokens) : Nat → List Char → Option Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (width,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+width) (line || inside) rev n tail
  | n+1, c :: cs => do
    guard (decide (c.toNat < 128))
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,width,tail) ← atom line c cs
    scan (pos+width) false (⟨kind,pos,line⟩::rev) n tail


def lex (s : String) : Option Tokens := do
  let cs := bytes s
  guard (KeyedScan.safeLines cs)
  scan 0 false [] s.utf8ByteSize cs

def view : String → Option View
  | "Int32Array" => some .int32
  | "Uint32Array" => some .uint32
  | "BigInt64Array" => some .bigInt64
  | "BigUint64Array" => some .bigUint64
  | _ => none

def collection : String → Option Alloc
  | "Map" => some .map
  | "Set" => some .set
  | "WeakMap" => some .weakMap
  | "WeakSet" => some .weakSet
  | _ => none

def construct : Reader Init := fun t => do
  let (c,t) ← word (← take [.word "new"] t)
  if let some k := view c then
    let (x,t) ← word (← take [.lp,.lb] t)
    let (y,t) ← word (← take [.comma] t)
    return (.typed k x y,← take [.rb,.rp] t)
  if c = "WeakRef" then return (.alloc .weakRefObject,← take [.lp,.lc,.rc,.rp] t)
  let k ← collection c
  return (.alloc k,← take [.lp,.rp] t)

def cast : Reader Init := fun t => do
  let (c,t) ← word t
  guard (c == "BigInt" || c == "Symbol")
  let (s,t) ← text (← take [.lp] t)
  return (if c = "Symbol" then .symbol s else .bigInt s,← take [.rp] t)

def power : Reader Init
  | ⟨.decimal x,_,_⟩::⟨.word "**",_,_⟩::⟨.decimal y,_,_⟩::
      ⟨.sign true,_,_⟩::⟨.decimal d,_,_⟩::t => some (.power x y d,t)
  | _ => none

def literal : Reader Init := fun t => do
  if let some t := take [.lc,.rc] t then return (.alloc .plain,t)
  if let some t := take [.lb,.rb] t then return (.alloc .array,t)
  if let some t := take [.word "function",.lp,.rp,.lc,.rc] t then return (.alloc .function,t)
  if let some t := take [.lp,.rp,.arrow,.lc,.rc] t then return (.alloc .arrow,t)
  if let some t := take [.word "class",.lc,.rc] t then return (.alloc .classExpr,t)
  let (d,t) ← datum t
  return (.data d,t)

def init (t : Tokens) := power t <|> construct t <|> cast t <|> literal t

def entry : Reader Declaration := fun t => do
  let (k,t) ← word t
  let (x,t) ← word t
  if k = "let" then return (⟨x,.data .undef⟩,← take [.semi] t)
  guard (k == "const")
  let (e,t) ← init (← take [.eq] t)
  return (⟨x,e⟩,← take [.semi] t)

def entries : Nat → Tokens → Option (List Declaration)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (d,t) ← entry t
    return d::(← entries n t)

end Read
end JsProof.Test262.KeyedValid

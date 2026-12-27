import Test262TypedArraySyntax

/-! Parse every statement. No string replacement, target-path input,
or filename selection contributes to a successful derivation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 9000

namespace JsProof.Test262.TypedArrayBrands
open Values

namespace Parser

def root : Reader Root
  | .word name :: .dot :: .word "prototype" :: xs =>
    if identifier name then some (⟨name,true⟩,xs) else none
  | .word name :: xs => if identifier name then some (⟨name,false⟩,xs) else none
  | _ => none

def key : Reader Member
  | .word "Symbol" :: .dot :: .word "species" :: xs => some (.species,xs)
  | .word "Symbol" :: .dot :: .word "toStringTag" :: xs => some (.tag,xs)
  | .word "Symbol" :: .dot :: .word "iterator" :: xs => some (.iterator,xs)
  | .text text :: xs => do
    guard (text.all (fun c => decide (c < 128)))
    return (.named (String.ofList (text.map Char.ofNat)),xs)
  | _ => none

def reference (ts : Tokens) : Option (Ref × Tokens) := do
  let (base,tail) ← root ts
  match tail with
  | .dot :: .word "call" :: .lp :: _ => return (⟨base,none⟩,tail)
  | .dot :: .word name :: xs =>
    guard (identifier name || name == "with")
    return (⟨base,some (.named name)⟩,xs)
  | .lb :: xs =>
    let (member,.rb :: rest) ← key xs | none
    return (⟨base,some member⟩,rest)
  | _ => return (⟨base,none⟩,tail)

def descriptor (ts : Tokens) : Option (Atom × Tokens) := do
  let (base,.comma :: xs) ← root ts | none
  let (member,.rp :: rest) ← key xs | none
  match rest with
  | .dot :: .word "get" :: tail => return (.descriptor base member true,tail)
  | _ => return (.descriptor base member false,rest)

def size : Reader Nat
  | .rp :: xs => some (0,xs)
  | .decimal n :: .rp :: xs => if n ≤ 4096 then some (n,xs) else none
  | _ => none

def buffer : Reader Buffer
  | .word "new" :: .word "ArrayBuffer" :: .lp :: xs => do
    let (n,rest) ← size xs
    return (.fresh n,rest)
  | .word name :: xs => if identifier name then some (.named name,xs) else none
  | _ => none

def atom : Reader Atom
  | .word "function" :: .lp :: .rp :: .lc :: .rc :: xs => some (.function,xs)
  | .lc :: .word key :: .lp :: .rp :: .lc :: .rc :: .rc :: .dot :: .word name :: xs =>
    if identifier key && key == name then some (.concise,xs) else none
  | .lc :: .rc :: xs => some (.plain,xs)
  | .lb :: .rb :: xs => some (.array,xs)
  | .word "Symbol" :: .lp :: .text _ :: .rp :: xs
  | .word "Symbol" :: .lp :: .rp :: xs => some (.symbol,xs)
  | .word "new" :: .word "ArrayBuffer" :: .lp :: xs => do
    let (n,rest) ← size xs
    return (.arrayBuffer n,rest)
  | .word "new" :: .word "DataView" :: .lp :: xs => do
    let (arg,.comma :: .decimal offset :: .comma :: .decimal n :: .rp :: rest) ← buffer xs | none
    guard (offset ≤ 4096 && n ≤ 4096)
    return (.dataView arg offset n,rest)
  | .word "new" :: .word "Int8Array" :: .lp :: xs => do
    let (n,rest) ← size xs
    return (.int8Array n,rest)
  | .word "Object" :: .dot :: .word "getOwnPropertyDescriptor" :: .lp :: xs => descriptor xs
  | ts => do
    if let some (v,xs) := SearchScripts.Parser.scalar ts then return (.scalar v,xs)
    let (r,xs) ← reference ts
    return (.ref r,xs)

def arguments : Nat → Reader (List Atom)
  | _,.rp :: xs => some ([],xs)
  | 0,_ => none
  | n+1,ts => do
    let (x,rest) ← atom ts
    match rest with
    | .rp :: xs => return ([x],xs)
    | .comma :: xs =>
      let (ys,tail) ← arguments n xs
      return (x :: ys,tail)
    | _ => none

def invoke (d : Dispatch) (r : Ref) (xs : Tokens) : Option (Probe × Tokens) := do
  let (args,rest) ← arguments 8 xs
  return (.invoke d r args,rest)

def probe : Reader Probe
  | .word "typeof" :: xs => do
    let (r,rest) ← reference xs
    return (.typeOf r,rest)
  | .word "new" :: xs => do
    let (r,.lp :: rest) ← reference xs | none
    invoke .construct r rest
  | ts => do
    let (r,tail) ← reference ts
    match tail with
    | .dot :: .word "call" :: .lp :: rest => invoke .call r rest
    | .lp :: rest => invoke .direct r rest
    | _ => return (.read r,tail)

def statement : Reader Statement
  | .word "var" :: .word name :: .gt :: xs => do
    guard (bindingName name)
    let (v,.semi :: rest) ← atom xs | none
    return (.bind name v,rest)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" ::
      .comma :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (actual,rest) ← probe xs
    let .semi :: .rc :: rest := rest | none
    return (.throws actual,← AccessorScripts.Parser.endAssertion rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let (actual,.comma :: rest) ← probe xs | none
    let (expected,tail) ← atom rest
    return (.same actual expected,← AccessorScripts.Parser.endAssertion tail)
  | _ => none

def statements : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (st,rest) ← statement ts
    return st :: (← statements n rest)

end Parser

def isObservation : Statement → Bool
  | .bind .. => false
  | _ => true

def parse (ts : Lex.Tokens) : Option Program := do
  let input := ts.map Lex.Token.kind
  guard (input.any fun kind => match kind with | .word "TypedArray" => true | _ => false)
  let body ← Parser.statements input.length input
  guard (body.any isObservation)
  return body

end JsProof.Test262.TypedArrayBrands

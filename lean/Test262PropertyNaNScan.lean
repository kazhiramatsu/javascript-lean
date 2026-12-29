import Test262KeyedScan

/-! Only the loop's outer numeric index may occur in a template
diagnostic. Reject escapes, embedded expressions and a second hole. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.PropertyNaN
open Values

abbrev Tokens := Lex.Tokens

def template : Bool → Nat → List Char → Option (Nat × List Char)
  | _,_,[] => none
  | false,n,'$' :: '{' :: 'i' :: 'd' :: 'x' :: '}' :: cs => template true (n+6) cs
  | true,n,'`' :: cs => some (n+1,cs)
  | seen,n,c :: cs =>
    if c == '`' || c == '$' || c == '\\' || c.toNat < 32 || 126 < c.toNat || n ≥ 240 then none
    else template seen (n+1) cs

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) := do
  match c,cs with
  | '`',rest =>
    let (w,t) ← template false 1 rest
    return (.word "<index-template>",w,t)
  | '!', '=' :: '=' :: t => return (.word "!==",3,t)
  | '=', '=' :: '=' :: t => return (.word "===",3,t)
  | '<',_ => return (.word "<",1,cs)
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

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  if KeyedScan.safeLines cs then
    match scan 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported NaN property token"
  else reject "syntax" "unsupported Unicode line separator"
end JsProof.Test262.PropertyNaN

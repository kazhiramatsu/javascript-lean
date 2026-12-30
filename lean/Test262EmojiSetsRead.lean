import Test262EmojiSetsCheck

/-! Propose an AST from quoted phrases. This untrusted shortcut
does not decide admissibility. Every accepted Script must round-trip
through the independently defined printable grammar. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.EmojiSets
open RegExp.Emoji

def categories : List Category :=
  [.basic,.keycap,.flag,.tag,.modifier,.zwj,.rgi]

def numeral (digits : List Char) :=
  digits.foldl (fun n c => n*16 + (if c ≤ '9' then c.toNat - 48 else c.toNat - 55)) 0

def point : List Char → Option (Nat × List Char)
  | '\\' :: 'u' :: '{' :: a :: b :: c :: d :: e :: '}' :: rest =>
    some (numeral [a,b,c,d,e],rest)
  | '\\' :: 'u' :: '{' :: a :: b :: c :: d :: e :: f :: '}' :: rest =>
    some (numeral [a,b,c,d,e,f],rest)
  | '\\' :: 'u' :: a :: b :: c :: d :: rest => some (numeral [a,b,c,d],rest)
  | '\\' :: 'x' :: a :: b :: rest => some (numeral [a,b],rest)
  | c :: rest => some (c.toNat,rest)
  | [] => none

def item : Nat → List Nat → List Char → Option (List Nat × List Char)
  | _,rev,'"' :: rest => some (rev.reverse,rest)
  | 0,_,_ => none
  | n+1,rev,cs => do
    let (x,tail) ← point cs
    item n (x :: rev) tail

def array : Nat → Strings → List Char → Option (Strings × List Char)
  | 0,_,_ => none
  | n+1,rev,cs =>
    match cs.dropWhile (fun c => c == ',' || c == ' ' || c == '\n') with
    | ']' :: rest => some (rev.reverse,rest)
    | '"' :: rest => do
      let (s,tail) ← item 16 [] rest
      array n (s :: rev) tail
    | _ => none

def propose (scriptText : String) : Option Program := do
  let cs := bytes scriptText
  let p ← categories.find? fun k => (bytes (start k)).isPrefixOf cs
  let (yes,rest) ← array 4097 [] (cs.drop (bytes (start p)).length)
  let marker := bytes ",\n  nonMatchStrings: ["
  if marker.isPrefixOf rest then
    let (no,_) ← array 257 [] (rest.drop marker.length)
    return ⟨p,yes,some no⟩
  else return ⟨p,yes,none⟩

def candidate (e : Edition) (source : String) : Bool :=
  match propose source with
  | none => false
  | some p => p.source == source && p.check e

end JsProof.Test262.EmojiSets

import Test262JSONNonHookRun

/-! Read a regex body and its delimiters contiguously. Comments are
still handled by the ordinary scanner. Flags and computed properties
are outside this grammar. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.JSONNonHook
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Reader Input)
open PrototypeGlobals (finish)
open PrototypeGuards (consume)
open GeneratorMeta (ascii)

def regex : List Char → Option (Input × List Char)
  | [] => none
  | c :: cs => do
    let (.symbol (.word name),'/'::tail) ← Runtime.Lex.read false false c cs | none
    let letters := ascii name
    guard (word letters && !tail.head?.any idPart)
    return ([.word "#regex",.str letters],tail)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    if c == '/' && !cs.head?.any (fun d => d == '/' || d == '*') then
      let (tokens,rest) ← regex cs
      return ObjectBox.Scanner.emit line tokens (← scan n false rest)
    if digit c then
      let (tokens,rest) ← ObjectBox.Scanner.numeric c cs
      return ObjectBox.Scanner.emit line tokens (← scan n false rest)
    let (part,rest) ← NumberRange.piece line c cs
    return part.emit line (← scan n part.after rest)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => JsProof.reject "jsonNonHook" "unsupported non-method token"

def atom : Reader Atom
  | .word "#regex" :: .str pattern :: ts => some (.pattern pattern,ts)
  | .lb :: .rb :: ts => some (.emptyArray,ts)
  | ts => do
    let (v,tail) ← JSONDirect.literal ts
    return (.scalar v,tail)

def statements : Nat → Input → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | n+1,ts => do
    let ts ← consume [.word "assert",.dot,.word "sameValue",.lp,.word "JSON",.dot,
      .word "stringify",.lp,.lc] ts
    let (key,.colon :: ts) ← JSONStringify.label ts | none
    guard (key = Objects.JSONWrite.field)
    let (v,.rc :: .rp :: .comma :: .str expected :: ts) ← atom ts | none
    return ⟨v,expected⟩ :: (← statements n (← finish ts))

def parse (tokens : Tokens) : Option Program := do
  let p ← statements 65 (NumberRange.separated tokens)
  guard (!p.isEmpty)
  return p

end JsProof.Test262.JSONNonHook

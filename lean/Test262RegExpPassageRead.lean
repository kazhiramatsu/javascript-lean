import Test262RegExpPassageRun
import Test262RegExpSweepTerms
import Test262RegExpNameMatchSource

/-! A complete declaration prefix, nonempty sequence of quoted
operands and a line-initial Script tail. A nonfinal fragment closes
after a binary plus or contains only whitespace. No fragment may
hide syntax behind a line comment or split an escape. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpPassage
open Values (Text)
open TypedArrayBrands (Tokens)

def introName (s : String) : Option String := do
  guard (!(bytes s).contains '/')
  let ts ← RegExpScan.first s
  let [.word "var",.word name,.gt] := ts.map Lex.Token.kind | none
  guard (Realm.scriptIdentifier name)
  return name

def literals (last : Bool) : Nat → List Char → Option (List Text)
  | 0,_ => none
  | n+1,cs => do
    match cs.dropWhile whitespace with
    | [] => if last then none else return []
    | '"' :: tail =>
      let (s,rest) ← Text.quoted '"' tail
      match rest.dropWhile whitespace with
      | [] => if last then return [s] else none
      | ';'::more =>
        guard (last && more.all whitespace)
        return [s]
      | '+'::more => return s :: (← literals last n more)
      | _ => none
    | _ => none

def decode (last : Bool) (s : String) : Option (List Text) := do
  let cs := bytes s
  guard (cs.all fun c => c.toNat < 128)
  literals last (cs.length+1) cs

def read : List String → Option Words
  | [] => some []
  | s::ss => do
    let ws ← decode ss.isEmpty s
    return ws :: (← read ss)

structure Input where
  subject : String
  words : Words
  tail : Lex.Tokens
  deriving Lean.ToExpr

def tokenize (a : String) (ss : List String) (b : String) : Option Input := do
  let name ← introName a
  let words ← read ss
  let tail ← RegExpScan.continuation 0 b.utf8ByteSize b
  return ⟨name,words,tail⟩

def lex (a : String) (ss : List String) (b src : String) : Result Input :=
  if src = RegExpNameParts.join (a::ss ++ [b]) then
    match tokenize a ss b with
    | some ts => .ok ts
    | none => reject "syntax" "invalid literal input or loop tokens"
  else reject "syntax" "source partition mismatch"

-- This deterministic cut serves short controls. The replay adapter
-- may propose many more fragments, with the same tokenization checks.
def cut (rev : List Char) : List Char → List Char × List Char
  | [] => (rev.reverse,[])
  | '\n'::'v'::'a'::'r'::' '::cs => (rev.reverse,'\n'::'v'::'a'::'r'::' '::cs)
  | c::cs => cut (c::rev) cs

def lexAll (src : String) :=
  let cs := bytes src
  let a := cs.takeWhile (· != '"')
  let (xs,b) := cut [] (cs.dropWhile (· != '"'))
  lex (String.ofList a) [String.ofList xs] (String.ofList b) src

def branch (z k : String) : Tokens → Option Tokens
  | .word "if" :: .lp :: .word v :: .word "!==" :: .word "null" :: .rp ::
      .lc :: .word counter :: .question :: .semi :: .rc ::
      .word "else" :: .lc :: .word "break" :: .semi :: .rc ::
      .rc :: .word "while" :: .lp :: .decimal 1 :: .rp :: .semi :: rest => do
    guard (v = z ∧ counter = k)
    return rest
  | _ => none

def body (r s k : String) : Tokens → Option (String × Tokens)
  | .word "do" :: .lc :: .word "var" :: .word z :: .gt ::
      .word receiver :: .dot :: .word "exec" :: .lp :: .word arg :: .rp :: .semi :: rest => do
    guard (Realm.scriptIdentifier z)
    guard (receiver = r ∧ arg = s)
    return (z,← branch z k rest)
  | _ => none

def assertion (k y : String) : Tokens → Option Unit
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word actual ::
      .comma :: .word want :: xs => do
    guard (k = actual ∧ y = want)
    let [] ← RegExpSweep.Parser.close xs | none
  | _ => none

def suffix (s : String) : Tokens → Option Script
  | .word "var" :: .word y :: .gt :: .decimal target :: .semi :: ts => do
    guard (Realm.scriptIdentifier y && target ≤ Objects.ArraySearch.limit)
    let ((r,pattern,k),rest) ← RegExpSweep.Parser.declarations ts
    let (z,xs) ← body r s k rest
    assertion k y xs
    let raw ← RegExpModifier.spelling pattern
    let rx : RegExpSetSite.Literal := ⟨raw.pattern,raw.code⟩
    let code ← compile rx.pattern rx.flags
    let a : Vars := ⟨⟨s,r,k⟩,y,z⟩
    guard (fresh a)
    return ⟨a,rx,code,target⟩
  | _ => none

def parse (ts : Input) : Option Program := do
  guard (!(terms ts.words).isEmpty)
  let a ← suffix ts.subject (ts.tail.map Lex.Token.kind)
  return ⟨a,ts.words⟩

end JsProof.Test262.RegExpPassage

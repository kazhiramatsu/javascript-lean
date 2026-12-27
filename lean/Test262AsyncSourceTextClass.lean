import Test262AsyncSourceTextMember

/-!
ECMA-262 (2025) §15.7. Class declarations and expressions, with separate capture rules for the whole class and a selected private method. The grammar fixes the fresh class binding, private name, method call and receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSourceText
open JsProof.Test262.Runtime (Lexeme)

/-- When the class itself is stringified, retain the entire class
production. In particular the explicit constructor's spelling alone
would not be the source of the class. This profile never instantiates
the derived classes. -/
def classForm (expr : Bool) (name : String) (body : List Lexeme) (ts : Tokens) :
    Option (Binding × Tokens) := do
  let input ← if expr then take [.word "let",.word name,.eq] ts else some ts
  let ts ← take [.word "class",.word name] input
  let after ← take body ts
  let source ← capture input after
  let ts ← if expr then take [.semi] after else some after
  return (⟨name,.literal source⟩,ts)

def classChain (expr : Bool) (input : Tokens) : Option Program := do
  let (a,ts) ← classForm expr "A" [.lc,.rc] input
  let (b,ts) ← classForm expr "B" [.word "extends",.word "A",.lc,.rc] ts
  let (c,ts) ← classForm expr "C" [.word "extends",.word "B",.lc,.word "m",.lp,.rp,
    .lc,.rc,.rc] ts
  finish [a,b,c] ts

def extendsFunction (expr : Bool) (input : Tokens) : Option Program := do
  let (a,ts) ← classForm expr "A" [.word "extends",.word "B",.lc,
    .word "constructor",.lp,.rp,.lc,.semi,.rc,.word "m",.lp,.rp,.lc,.rc,.rc] input
  finish [a] ts [.word "function",.word "B",.lp,.rp,.lc,.rc]

def extendsClass (input : Tokens) : Option Program := do
  let (a,ts) ← classForm false "A" [.word "extends",.word "class",.word "B",.lc,.rc,.lc,.rc] input
  finish [a] ts

def classes (expr : Bool) (ts : Tokens) : Option Program :=
  classChain expr ts <|> extendsFunction expr ts <|> extendsClass ts

/-- The only receiver is C itself or the single instance built with
its default constructor. The method named assert is called with that
base as this. These forms cannot expose a foreign private name. -/
def privateCall (expr classObject : Bool) (ts : Tokens) : Option Program := do
  let ts ← match expr, classObject with
    | true,true => take [.word "let",.word "C",.eq,.word "class",.lc] ts
    | true,false => take [.word "let",.word "c",.eq,.word "new",.lp,.word "class",.lc] ts
    | false,_ => take [.word "class",.word "C",.lc] ts
  let (place,input) := classHome ts
  let after ← take [.word "#f",.lp,.rp,.lc,.rc] input
  let source ← capture input after
  let ts ← if classObject then take [.word "static"] after else some after
  let ts ← take [.word "assert",.lp,.word "expected",.rp,.lc,
    .word "assertToStringOrNativeFunction",.lp,.word "this",.dot,.word "#f",.comma,
    .word "expected",.rp,.semi,.rc,.rc] ts
  let ts ← match expr,classObject with
    | true,true => take [.semi] ts
    | true,false => take [.rp,.semi] ts
    | false,true => some ts
    | false,false =>
      take [.word "let",.word "c",.eq,.word "new",.word "C",.lp,.rp,.semi] ts
  let receiverName := if classObject then "C" else "c"
  let (expected,ts) ← literal (← take [.word receiverName,.dot,.word "assert",.lp] ts)
  let [] ← take [.rp,.semi] ts | none
  let own := if place = .classObject then Place.privateClass else .privateInstance
  let queried := if classObject then Place.privateClass else .privateInstance
  let value := Definition.method ⟨own,units "#f",.value⟩ ⟨queried,units "#f",.value⟩ source
  return ⟨[⟨"this.#f",value⟩],[⟨"this.#f",expected⟩]⟩

def parseTokens (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.word "class",_,_,_⟩ :: ⟨.word "A",_,_,_⟩ :: _ => classes false ts
  | ⟨.word "class",_,_,_⟩ :: ⟨.word "C",_,_,_⟩ :: _ =>
    privateCall false false ts <|> privateCall false true ts
  | ⟨.word "let",_,_,_⟩ :: ⟨.word "A",_,_,_⟩ :: _ => classes true ts
  | ⟨.word "let",_,_,_⟩ :: ⟨.word "C",_,_,_⟩ :: _ => privateCall true true ts
  | ⟨.word "let",_,_,_⟩ :: ⟨.word "c",_,_,_⟩ :: _ => privateCall true false ts
  | ⟨.word "let",_,_,_⟩ :: ⟨.word "x",_,_,_⟩ :: _ => members ts
  | ⟨.word "let",_,_,_⟩ :: ⟨.word "f",_,_,_⟩ :: _ =>
    computedMembers ts <|> expression ts <|> arrows ts <|> creation ts
  | ⟨.word "let",_,_,_⟩ :: _ => creation ts
  | ⟨.word "async",_,_,_⟩ :: _ => declaration ts <|> creation ts
  | ⟨.word "function",_,_,_⟩ :: _ => declaration ts <|> escaped ts
  | _ => none

def parse (s : Stream) : Option Program := parseTokens s.tokens

end JsProof.Test262.AsyncSourceText

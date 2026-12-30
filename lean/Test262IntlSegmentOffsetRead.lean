import Test262IntlSegmentOffsetArgs

/-!
Complete operand lists are required in order. Consume exact decimal tokens, including E/e, and preserve line boundaries in the three conversion methods. Only literals from the table are accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentOffset
open Values


open Runtime.Lex (Part)
open IntlDateFraction (extra take immediate)
private def stringUnits (s : String) := (bytes s).map Char.toNat
abbrev Tokens := Runtime.Tokens
abbrev Words := List Runtime.Lexeme

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    let (part,tail) ←
      (if c = '0' || c = '1' then
        ["14.9E-1","14.9e-1","1.49","0.49","0.1"].findSome? (fun s => extra s (c::cs))
       else none) <|> Runtime.Lex.read false line c cs
    let rest ← scan fuel part.after tail
    return part.emit line rest

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported offset token"

def q (s : String) := Runtime.Lexeme.str (stringUnits s)
def object (key out : Words) (ts : Tokens) : Option Tokens := do
  let t ← take ([.lc] ++ key ++ [.lp,.rp,.lc,.word "return"]) ts
  immediate (out ++ [.semi,.rc,.rc]) t

def arg (one : Bool) (a : Arg) (ts : Tokens) : Option Tokens :=
  match a with
  | .integer n => take [.number n] ts
  | .negativeZero => take [.minus,.number 0] ts
  | .nan => take [.word "NaN"] ts
  | .literal neg raw => take ((if neg then [.minus] else []) ++ [.word raw]) ts
  | .boolean b => take [.word (if b then "true" else "false")] ts
  | .string s => take [.str s] ts
  | .null => take [.word "null"] ts
  | .missing => take [.word "undefined"] ts
  | .stringer => object [.word "toString"] [q (if one then "1" else "-0.1")] ts
  | .numberer => object [.word "valueOf"] (if one then [.number 1] else [.word "0.1"]) ts
  | .custom => object [.lb,.word "Symbol",.dot,.word "toPrimitive",.rb]
      (if one then [.number 1] else [.minus,.word "0.1"]) ts

def takeArgs (one : Bool) : List Arg → Tokens → Option Tokens
  | [],ts => take [.rb,.semi] ts
  | a::as',ts => do takeArgs one as' (← take [.comma] (← arg one a ts))

structure Program where
  one : Bool
  text : Text
  deriving Repr,Lean.ToExpr

def name (one : Bool) := if one then "index_to_one" else "index_to_zeros"

def tableHead (one : Bool) : Words :=
  [.word "const",.word "granularities",.eq,.lb,.word "undefined",.comma,q "grapheme",.comma,q "word"] ++
  (if one then [] else [.comma,q "sentence"]) ++
  [.rb,.semi,.word "const",.word (name one),.eq,.lb]

def each (s k : String) : Words :=
  [.word s,.dot,.word "forEach",.lp,.word "function",.lp,.word k,.rp,.lc]

def close : Words := [.rc,.rp,.semi]

def start (one sentence : Bool) : Words :=
  [.word "const",.word "segmenter",.eq,.word "new",.word "Intl",.dot,.word "Segmenter",.lp,
   .word "undefined",.comma,.lc,.word "granularity"] ++
  (if sentence then [.colon,q "sentence"] else []) ++
  [.rc,.rp,.semi,.word "const",.word "segment",.eq,.word "segmenter",.dot,.word "segment",.lp,
   .word "input",.rp,.semi] ++ each (name one) "index" ++
  [.word "const",.word "result",.eq,.word "segment",.dot,.word "containing",.lp,.word "index",.rp,.semi]

def assertion (one : Bool) (v : Runtime.Lexeme) (k : String) : Words :=
  [.word "assert",.dot,.word "sameValue",.lp,v,.comma,.word "result",.dot,.word k] ++
  (if one then [.comma,.word "msg",.plus,q (" " ++ k)] else []) ++ [.rp,.semi]

def comparison (one sentence : Bool) : Words :=
  if !one then assertion false (.number 0) "index" ++ assertion false (.word "input") "input"
  else
    [.word "const",.word "msg",.eq] ++
    (if sentence then [q "granularity: sentence index: "]
     else [q "granularity: ",.plus,.word "granularity",.plus,q " index: "]) ++
    [.plus,.word "index",.semi] ++
    assertion true (.number (if sentence then 0 else 1)) "index" ++
    assertion true (if sentence then .word "input" else q " ") "segment" ++
    assertion true (.word "input") "input"

def loop (one sentence : Bool) := start one sentence ++ comparison one sentence ++ close

def program (one : Bool) (s : Text) (ts : Tokens) : Option Program := do
  let t ← takeArgs one (samples one) (← take (tableHead one) ts)
  let t ← take (each "granularities" "granularity" ++ loop one false ++ close) t
  let [] ← if one then take (loop one true) t else some t | none
  return ⟨one,s⟩

def parse (ts : Tokens) : Option Program := do
  let ⟨.str s,_⟩::⟨.semi,_⟩::t ← take [.word "const",.word "input",.eq] ts | none
  program false s t <|> program true s t

end JsProof.Test262.IntlSegmentOffset

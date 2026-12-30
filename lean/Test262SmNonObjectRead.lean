import Test262SmNonObjectUse

/-!
Exact callback syntax with no line terminator before the arrow. The ellipsis requires three adjacent periods. Every numeric and string literal is read from source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmNonObject
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight optionalComma)
open SmDelegate (need)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'.'::'.'::'.'::cs => do pure (⟨.word "...",line⟩::(← scan n false cs))
  | n+1,line,c::cs => do
    let (part,tail) ← JsProof.Test262.Runtime.Lex.read false line c cs
    pure (part.emit line (← scan n part.after tail))

def lex (s : String) : Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs | reject "syntax" "unsupported iterator token"
  pure ts

def literal : Tokens → Option (Literal × Tokens)
  | ⟨.word "null",_⟩::ts => some (.plain .null,ts)
  | ⟨.word "undefined",_⟩::ts => some (.plain .undef,ts)
  | ⟨.word "true",_⟩::ts => some (.plain (.flag true),ts)
  | ⟨.word "false",_⟩::ts => some (.plain (.flag false),ts)
  | ⟨.number n,_⟩::ts => some (.plain (.number (.ofNat n)),ts)
  | ⟨.str s,_⟩::ts => some (.plain (.text s),ts)
  | ts => do pure (.iterator,← take [.word "Symbol",.dot,.word "iterator"] ts)

def values : Nat → Tokens → Option (List Literal × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (v,ts) ← literal ts
    if let some tail := take [.rb,.semi] (optionalComma ts) then pure ([v],tail)
    else
      let (vs,ts) ← values n (← take [.comma] ts)
      pure (v::vs,ts)

def openCheck (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] ts
  take [.arrow] (← tight ts)

def built (ts : Tokens) : Option (Consumer × Tokens) := do
  let ⟨.word n,_⟩::ts ← take [.word "new"] ts | none
  let c ← match n with
    | "Map" => some (Consumer.keyed .map)
    | "Set" => some (.keyed .set)
    | "WeakMap" => some (.keyed .weakMap)
    | "WeakSet" => some (.keyed .weakSet)
    | "Int8Array" => some .int8
    | _ => none
  pure (c,← take [.lp,.word "iterable",.rp] ts)

def staticFrom (ts : Tokens) : Option (Consumer × Tokens) := do
  let ⟨.word id,_⟩::ts := ts | none
  guard (id == "Array" || id == "Int8Array")
  let ts ← take [.dot,.word "from",.lp,.word "iterable",.rp] ts
  pure (if id = "Array" then .arrayFrom else .int8From,ts)

def alternatives : List (Consumer × List Lexeme) :=
  [(.arraySpread,[.lb,.word "...",.word "iterable",.rb]),
   (.callSpread,[.word "f",.lp,.word "...",.word "iterable",.rp]),
   (.forOf,[.lc,.word "for",.lp,.word "var",.word "x",.word "of",.word "iterable",.rp,.lc,.rc,.rc]),
   (.element,[.lc,.word "var",.lb,.word "a",.rb,.eq,.word "iterable",.semi,.rc]),
   (.rest,[.lc,.word "var",.lb,.word "...",.word "a",.rb,.eq,.word "iterable",.semi,.rc]),
   (.yieldStar,[.lc,.word "var",.word "g",.eq,.word "function",.star,.lp,.rp,.lc,
     .word "yield",.star,.word "iterable",.semi,.rc,.semi,.word "var",.word "v",.eq,.word "g",.lp,.rp,.semi,
     .word "v",.dot,.word "next",.lp,.rp,.semi,.rc])]

def fixed (ts : Tokens) : List (Consumer × List Lexeme) → Option (Consumer × Tokens)
  | [] => none
  | (c,words)::cs =>
    match need words ts with
    | some tail => some (c,tail)
    | none => fixed ts cs

def consume (ts : Tokens) : Option (Consumer × Tokens) := do
  let ts ← openCheck ts
  let (c,ts) ← built ts <|> staticFrom ts <|> fixed ts alternatives
  pure (c,← take [.rp,.semi] ts)

def consumers : Nat → Tokens → Option (List Consumer)
  | _,[⟨.rc,_⟩] => some []
  | 0,_ => none
  | n+1,ts => do
    let (x,ts) ← consume ts
    pure (x::(← consumers n ts))

end JsProof.Test262.SmNonObject

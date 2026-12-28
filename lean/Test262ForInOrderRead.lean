import Test262ForInOrderTokens

/-!
The admitted literal keys are fixed named properties and exact
array indices. Their values, both descriptor enumerability flags and
the supplied comparison arrays are source data. Only the delayed
assignment trial can execute a write during enumeration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInOrder
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken finish endObject booleanToken numberToken)
open GeneratorMeta (ascii num)
open JsProof.Values (Text)

def field (name : String) (ts : Tokens) : Option (Objects.Value × Tokens) := do
  scalar (← take [.word name,.colon] ts)

def root (ts : Tokens) : Option (Objects.Value × Objects.Value × Objects.Value × Tokens) := do
  let ts ← take [.lc] (← bindVar "o" ts)
  let (a,ts) ← field "p1" ts
  let (b,ts) ← field "p2" (← take [.comma] ts)
  let (c,ts) ← field "p3" (← take [.comma] ts)
  pure (a,b,c,← take [.semi] (← endObject ts))

def prototype (name : String) (ts : Tokens) : Option (Entries × Tokens) := do
  let (v,ts) ← field name (← take [.lc] (← bindVar "proto" ts))
  pure ([(ascii name,v)],← take [.semi] (← endObject ts))

def descriptor (name : String) (ts : Tokens) : Option (Change × Tokens) := do
  let (v,ts) ← scalar (← take [.str (ascii name),.colon,.lc,.word "value",.colon] ts)
  let (e,ts) ← booleanToken (← take [.comma,.word "enumerable",.colon] ts)
  pure (.define (ascii name) {value := some v,enumerable := some e},← endObject ts)

def shadow (ts : Tokens) : Option Program := do
  let (entries,ts) ← prototype "p2" ts
  let ts ← take [.word "Object",.dot,.word "create",.lp,.word "proto",.comma,.lc] (← bindVar "o" ts)
  let (a,ts) ← descriptor "p1" ts
  let (b,ts) ← descriptor "p2" (← take [.comma] ts)
  let ts ← take [.rp,.semi] (← endObject ts)
  simple {proto := entries,inherit := true,changes := [a,b]} ts

def inheritFrom (ts : Tokens) : Option Program := do
  let (entries,ts) ← prototype "p4" ts
  let (a,b,c,ts) ← root ts
  let ts ← take [.word "Object",.dot,.word "setPrototypeOf",.lp,.word "o",
    .comma,.word "proto",.rp,.semi] ts
  simple {own := seed a b c,proto := entries,changes := [.attach]} ts

def delayed (ts : Tokens) : Option Program := do
  let (a,b,c,ts) ← root ts
  let ts ← header .target ts
  let ts ← take [.word "if",.lp,.word "key",.same,.str (ascii "p1"),.rp,.lc] ts
  let (v,ts) ← dotted "o" "p4" ts
  let (q,[]) ← body (addition a b c v) (← take [.rc] ts) | none
  pure {first := q}

def indexed (ts : Tokens) : Option (Change × Tokens) := do
  let (n,ts) ← numberToken (← take [.word "o",.lb] ts)
  guard (n < 4294967295)
  let (v,ts) ← scalar (← take [.rb,.eq] ts)
  let .string name := Objects.Assign.indexKey n | none
  guard ((Objects.Key.string name).arrayIndex = some n)
  pure (.put name v,← take [.semi] ts)

def remove (name : String) := take [.word "delete",.word "o",.dot,.word name,.semi]

def reordered (ts : Tokens) : Option Program := do
  let (a,b,c,ts) ← root ts
  let (d,ts) ← dotted "o" "p4" ts
  let (x,ts) ← indexed ts
  let (y,ts) ← indexed ts
  let (z,ts) ← indexed ts
  let ts ← remove "p3" (← remove "p1" ts)
  let (v,ts) ← dotted "o" "p1" ts
  let changes := [Change.put (ascii "p4") d,x,y,z,.remove (ascii "p1"),.remove (ascii "p3"),
    .put (ascii "p1") v]
  simple {own := seed a b c,changes := changes} ts

def parse (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.word "var",_⟩ :: ⟨.word "obj",_⟩ :: _ => pair ts
  | ⟨.word "var",_⟩ :: ⟨.word "proto",_⟩ :: _ => shadow ts <|> inheritFrom ts
  | _ => delayed ts <|> reordered ts

end JsProof.Test262.ForInOrder

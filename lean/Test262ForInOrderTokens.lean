import Test262ForInOrderCheck

/-!
Two independent trials for data and getter redefinition, with
fresh function identities for the two accessor literals. Maintain
line-terminator information when accepting an omitted semicolon after
Object.defineProperty.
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

def scalar : Tokens → Option (Objects.Value × Tokens)
  | ⟨.number n,_⟩ :: ts => some (num n,ts)
  | ⟨.str s,_⟩ :: ts => some (.primitive (.text s),ts)
  | _ => none

def bindVar (name : String) := take [.word "var",.word name,.eq]

def dotted (name prop : String) (ts : Tokens) : Option (Objects.Value × Tokens) := do
  let (v,ts) ← scalar (← take [.word name,.dot,.word prop,.eq] ts)
  pure (v,← take [.semi] ts)

def values : Nat → Tokens → Option (List Text × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (v,ts) ← textToken ts
    match take [.comma] ts with
    | none => pure ([v],← take [.rb,.rp,.semi] ts)
    | some tail =>
      let (rest,ts) ← values n tail
      pure (v::rest,ts)

def header (label : Label) (ts : Tokens) : Option Tokens := do
  let ts ← bindVar label.output ts
  take [.lb,.rb,.semi,.word "for",.lp,.word "var",.word label.current,.word "in",
    .word label.variable,.rp,.lc] ts

def body (p : Plan) (ts : Tokens) : Option (Trial × Tokens) := do
  let label := p.label
  let ts ← take [.word label.output,.dot,.word "push",.lp,.word label.current,.rp,.semi,
    .rc,.word "assert",.dot,.word "compareArray",.lp,.word label.output,.comma,.lb] ts
  let (expected,ts) ← values 12 ts
  pure (⟨p,expected⟩,ts)

def simple (p : Plan) (ts : Tokens) : Option Program := do
  let (t,[]) ← body p (← header p.label ts) | none
  pure {first := t}

def define (target : String) := take [.word "Object",.dot,.word "defineProperty",
  .lp,.word target,.comma,.str (ascii "a"),.comma,.lc]

def getter := take [.word "get",.colon,.word "function",.lp,.rp,.lc,.rc]

def dataPart (ts : Tokens) : Option (Trial × Tokens) := do
  let ts ← take [.lc,.rc,.semi] (← bindVar "obj" ts)
  let (a,ts) ← dotted "obj" "a" ts
  let (b,ts) ← dotted "obj" "b" ts
  let (v,ts) ← scalar (← take [.word "value",.colon] (← define "obj" ts))
  let ts ← finish (← take [.rp] (← endObject ts))
  let changes := [Change.put (ascii "a") a,.put (ascii "b") b,.define (ascii "a") {value := some v}]
  body {label := .object,changes := changes} (← header .object ts)

def arrayPart (ts : Tokens) : Option (Trial × Tokens) := do
  let ts ← take [.lb,.rb,.semi] (← bindVar "arr" ts)
  let ts ← getter (← define "arr" ts)
  let ts ← take [.comma,.word "enumerable",.colon,.word "true",.comma,.word "configurable",
    .colon,.word "true"] ts
  let ts ← finish (← take [.rp] (← endObject ts))
  let (b,ts) ← dotted "arr" "b" ts
  let ts ← getter (← define "arr" ts)
  let ts ← finish (← take [.rp] (← endObject ts))
  let changes := [Change.define (ascii "a")
      { getter := some (some 3), enumerable := some true, configurable := some true },
    .put (ascii "b") b,.define (ascii "a") {getter := some (some 4)}]
  body {label := .array,changes := changes} (← header .array ts)

def pair (ts : Tokens) : Option Program := do
  let (a,ts) ← dataPart ts
  let (b,[]) ← arrayPart ts | none
  pure ⟨a,[b]⟩

end JsProof.Test262.ForInOrder

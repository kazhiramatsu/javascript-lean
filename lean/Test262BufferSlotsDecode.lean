import Test262BufferSlotsRead

/-!
The protected expression is consumed with its complete TypeError check, including
which side of the thunk the descriptor transplant occurs on. A short form requires
the matching named binding. Argument lists, view constructors and messages admit no code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferSlots
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers

open JsProof.Test262.Runtime (Lexeme Tokens)


inductive Program where
  | batch (groups : List Group)
  | prototype (access : Accessor)
  | calls (access : Accessor) (family : Family) (testType : Bool)
  deriving Lean.ToExpr, Repr, DecidableEq

namespace Read

def beginThrows (ts : Tokens) := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",
  .comma,.word "function",.lp,.rp,.lc] ts

def throws (body : List Lexeme) (ts : Tokens) : Option Tokens := do
  finish (← take (body ++ [.semi,.rc]) (← beginThrows ts))

def invoked (receiver : List Lexeme) : List Lexeme :=
  [.word "getter",.dot,.word "call",.lp] ++ receiver ++ [.rp]

def probe (receiver : List Lexeme) (ts : Tokens) := throws (invoked receiver) ts

def viaPrototype (ts : Tokens) : Option Program := do
  let ⟨.word ctor,_⟩ :: r ← beginThrows ts | none
  let ⟨.word name,_⟩ :: r ← take [.dot,.word "prototype",.dot] r | none
  let k ← field (← family ctor) (ascii name)
  let [] ← finish (← take [.semi,.rc] r) | none
  return .prototype k

def descriptor (ts : Tokens) : Option (Accessor × Bool × Tokens) := do
  let ⟨.word v,_⟩ :: r ← take [.word "var"] ts | none
  let ⟨.word c,_⟩ :: r ← take [.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp] r | none
  let ⟨.str s,_⟩ :: r ← take [.dot,.word "prototype",.comma] r | none
  let k ← field (← family c) s
  if v = "getter" then
    return (k,false,← take [.rp,.dot,.word "get",.semi] r)
  guard (v = k.name)
  return (k,true,← take [.rp,.semi,.word "var",.word "getter",.eq,.word v,.dot,.word "get",.semi] r)

def checkedType (ts : Tokens) : Bool × Tokens :=
  match take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof",.word "getter",.comma,
    .str (ascii "function"),.rp,.semi] ts with
  | some t => (true,t)
  | none => (false,ts)

def primitiveChecks (ts : Tokens) : Option Family := do
  let r ← probe [.word "undefined"] ts
  let r ← probe [.word "null"] r
  let r ← probe [.number 42] r
  let r ← probe [.str (ascii "1")] r
  let r ← probe [.word "true"] r
  let r ← probe [.word "false"] r
  let r ← take [.word "var",.word "s",.eq,.word "Symbol",.lp,.str (ascii "s"),.rp,.semi] r
  let [] ← probe [.word "s"] r | none
  return .primitives

def backing (ts : Tokens) : Option (Bool × Tokens) := do
  if let some r := take [.number 8] ts then return (false,r)
  let r ← take [.word "new",.word "SharedArrayBuffer",.lp,.number 8,.rp] ts
  return (true,r)

def objectChecks (ts : Tokens) : Option Family := do
  let r ← probe [.lc,.rc] ts
  let r ← probe [.lb,.rb] r
  let (s,r) ← backing (← take [.word "var",.word "ta",.eq,.word "new",.word "Int8Array",.lp] r)
  let r ← probe [.word "ta"] (← take [.rp,.semi] r)
  let ⟨.word c,_⟩ :: r ← take [.word "var",.word "dv",.eq,.word "new",.word "DataView",
    .lp,.word "new"] r | none
  let t ← family c
  let r ← take [.lp,.number 8,.rp,.comma,.number 0,.rp,.semi] r
  let [] ← probe [.word "dv"] r | none
  return .objects s t

def creation (s : Bool) : List Lexeme :=
  [.word "var",.word (if s then "sab" else "ab"),.eq,.word "new",
   .word (if s then "SharedArrayBuffer" else "ArrayBuffer"),.lp,.number 4,.rp,.semi]

def localCheck (ts : Tokens) : Option Family := do
  let [] ← throws (creation false ++ invoked [.word "ab"]) ts | none
  return .buffer false .absent

def simple (ts : Tokens) : Option Family := do
  if let some [] := throws [.word "getter",.lp,.rp] ts then return .bare
  primitiveChecks ts <|> objectChecks ts <|> localCheck ts

def define (v k : String) (short : Bool) : List Lexeme :=
  [.word "Object",.dot,.word "defineProperties",.lp,.word v,.comma,.lc,.word k] ++
    (if short then [] else [.colon,.word k]) ++ [.rc,.rp,.semi]

def placement (v k : String) : Tokens → Option Install
  | [] => some .absent
  | ts@(_ :: _) => do
    let read := [.word v,.dot,.word k]
    if let some [] := throws (define v k true ++ read) ts then return .inside
    let [] ← throws read (← take (define v k false) ts) | none
    return .outside

def foreign (k : Accessor) (shared : Bool) (ts : Tokens) : Option Program := do
  let (checked,r) := checkedType (← take (creation shared) ts)
  let v := if shared then "sab" else "ab"
  let r ← probe [.word v] r
  return .calls k (.buffer shared (← placement v k.name r)) checked

def viaDescriptor (ts : Tokens) : Option Program := do
  let (k,retained,r) ← descriptor ts
  if retained then foreign k false r <|> foreign k true r
  else
    let (checked,r) := checkedType r
    return .calls k (← simple r) checked

def positive (ts : Tokens) : Option Program := do
  let gs ← groups [] 8 ts
  guard (!gs.isEmpty)
  return .batch gs

end Read

def parse (ts : Tokens) : Option Program :=
  Read.positive ts <|> Read.viaPrototype ts <|> Read.viaDescriptor ts

end JsProof.Test262.BufferSlots

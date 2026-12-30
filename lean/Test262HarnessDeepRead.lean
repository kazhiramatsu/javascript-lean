import Test262HarnessDeepRun

/-!
The two supported bigint spellings have dedicated markers unavailable to IdentifierName. All expression, literal and statement boundaries are consumed. Binding and property spellings are disjoint from helper or intrinsic names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessDeep
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'1'::'n'::cs => do pure (⟨.word "#big1",line⟩::(← scan n false cs))
  | n+1,line,'2'::'n'::cs => do pure (⟨.word "#big2",line⟩::(← scan n false cs))
  | n+1,line,c::cs => do
    let (part,tail) ← Runtime.Lex.read false line c cs
    let ts ← scan n part.after tail
    pure (part.emit line ts)

def lex (s : String) : Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs | reject "syntax" "unsupported deep assertion token"
  pure ts

namespace Decode

abbrev Read := HarnessSelf.Read

def variableName : Read String
  | ⟨.word name,_⟩::t => do
    guard (["a","b","s1","s2"].contains name)
    pure (name,t)
  | _ => none

def keyName : Read Text
  | ⟨.word name,_⟩::t => do
    guard (["a","b","x"].contains name)
    pure (ascii name,t)
  | _ => none

def items (read : Read Expr) : Nat → Read (List Expr)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← read ts
    match t with
    | ⟨.rb,_⟩::u => pure ([x],u)
    | ⟨.comma,_⟩::u =>
      let (xs,t) ← items read n u
      pure (x::xs,t)
    | _ => none

def fields (read : Read Expr) : Nat → Read (List Text × List Expr)
  | 0,_ => none
  | n+1,ts => do
    let (k,t) ← keyName ts
    let (x,t) ← read (← take [.colon] t)
    match t with
    | ⟨.rc,_⟩::u => pure (([k],[x]),u)
    | ⟨.comma,_⟩::u =>
      let ((ks,xs),t) ← fields read n u
      pure ((k::ks,x::xs),t)
    | _ => none

def expr : Nat → Read Expr
  | 0,_ => none
  | _+1,⟨.word "#big1",_⟩::t => some (.literal (.big 1),t)
  | _+1,⟨.word "#big2",_⟩::t => some (.literal (.big 2),t)
  | _+1,⟨.word "true",_⟩::t => some (.literal (.flag true),t)
  | _+1,⟨.word "false",_⟩::t => some (.literal (.flag false),t)
  | _+1,⟨.word "null",_⟩::t => some (.literal .null,t)
  | _+1,⟨.word "undefined",_⟩::t => some (.literal .undef,t)
  | _+1,⟨.str v,_⟩::t => do
    guard (v.length ≤ 256)
    pure (.literal (.text v),t)
  | _+1,⟨.number k,_⟩::t => do
    guard (k ≤ 2)
    pure (.literal (.number (.ofNat k)),t)
  | _+1,⟨.word "Symbol",_⟩::t => do pure (.symbol,← take [.lp,.rp] t)
  | n+1,⟨.word "Object",_⟩::t => do
    let (value,t) ← expr n (← take [.lp] t)
    pure (.box value,← take [.rp] t)
  | n+1,⟨.lc,_⟩::t => do
    match take [.rc] t with
    | some u => pure (.fields [] [],u)
    | none =>
      let ((keys,xs),t) ← fields (expr n) 8 t
      pure (.fields keys xs,t)
  | n+1,⟨.lb,_⟩::t => do
    match take [.rb] t with
    | some u => pure (.array [],u)
    | none =>
      let (xs,t) ← items (expr n) 12 t
      pure (.array xs,t)
  | n+1,⟨.word "new",_⟩::⟨.word name,_⟩::⟨.lp,_⟩::t => do
    guard (name = "Map" ∨ name = "Set")
    let paired := decide (name = "Map")
    match take [.rp] t with
    | some u => pure (.collection paired [],u)
    | none =>
      let (arg,t) ← expr n t
      pure (.collection paired [arg],← take [.rp] t)
  | _+1,ts => do
    let (x,t) ← variableName ts
    pure (.ref x,t)

def assertion (bad : Bool) (ts : Tokens) : Option (Statement × Tokens) := do
  let t ← take [.word "assert",.dot,.word "deepEqual",.lp] ts
  let (x,t) ← expr 16 t
  let (y,t) ← expr 16 (← take [.comma] t)
  let t ← take [.rp,.semi] t
  pure (.probe bad x y,← if bad then take [.rc,.rp,.semi] t else some t)

def statement : Read Statement
  | ⟨.word "var",_⟩::ts => do
    let (name,ts) ← variableName ts
    let (value,t) ← expr 16 (← take [.eq] ts)
    pure (.bind name value,← take [.semi] t)
  | ts@(⟨.word "assert",_⟩::_) => do
    match take [.word "assert",.dot,.word "throws",.lp,.word "Test262Error",.comma,
        .word "function",.lp,.rp,.lc] ts with
    | some t => assertion true t
    | none => assertion false ts
  | ts => do
    let (name,t) ← variableName ts
    let (k,t) ← keyName (← take [.dot] t)
    let (value,t) ← variableName (← take [.eq] t)
    pure (.link name k value,← take [.semi] t)

def program : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← statement t
    pure (x::(← program n t))
end Decode

def parse := Decode.program 48

end JsProof.Test262.HarnessDeep

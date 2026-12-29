import Test262StackGuardRun
import Test262StackNativeRead

/-!
Read complete native constructor loops. Every call checks its argument count, receiver and assertion type. Require all three distinct integrity operations in order. Each return in a coercion method or own getter must have its value on the same line.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackGuard
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

open StackProbe (Frame Made make initial depth address object group)
open StackAccess (Render)
open ErrorIdentity (prototypeKey)

open StackNative (Extends noString hasString frameEdit)

open StackAccess (setStack)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)
open StackAccess (same accessorHead throws caught callHead feature row)
open StackNative (newError last)
open StackProbe (loop has endLabel stk)
abbrev lex := StackAccess.lex

def call (name : String) : List Lexeme :=
  [.word "set",.dot,.word "call",.lp,.word name,.comma]

def throwsCall (name : String) (ts : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← string (← take (throws ++ call name) ts)
  return (s,← take ([.rp] ++ caught) t)

def omitted (ts : Tokens) : Option Program := do
  let (s,t) ← newError "err" "Ctor" ts
  let [] ← take (callHead .set ++ [.word "err",.rp] ++ caught ++
    [.comma,.word "Ctor",.dot,.word "name",.rp,.semi,.rc]) t | none
  return .badInput false s

def method (name : String) (ts : Tokens) : Option Tokens := do
  let ⟨.str _,false⟩::t ← take [.word name,.colon,.word "function",.lp,.rp,.lc,.word "return"] ts | none
  take [.semi,.rc,.comma] t

def nonString (ts : Tokens) : Option Program := do
  let z ← method "valueOf" (← method "toString" (← take [.word "var",.word "coercible",.eq,.lc] ts))
  let u ← row [.word "undefined"] (← take [.rc,.semi,.word "var",.word "badValues",.eq,.lb] z)
  let n ← row [.word "null"] (← take [.comma] u)
  let t ← row [.word "true"] (← take [.comma] n)
  let f ← row [.word "false"] (← take [.comma] t)
  let i ← row [.number 1] (← take [.comma] f)
  let a ← row [.lc,.rc] (← take [.comma] i)
  let b ← row [.lb,.rb] (← take [.comma] a)
  let c ← row [.word "coercible"] (← take [.comma] b)
  let d ← row [.word "new",.word "String",.lp,.str (ascii "boxed"),.rp] (← take [.comma] c)
  let g ← row [.word "Symbol",.lp,.str (ascii "s"),.rp] (← take ([.comma] ++ feature "Symbol") d)
  let h ← row [.word "BigInt",.lp,.number 0,.rp] (← take ([.comma] ++ feature "BigInt") g)
  let (s,j) ← newError "err" "Ctor" (← take ([.rb,.semi] ++ loop "Ctor") h)
  let k ← take ([.word "for",.lp,.word "var",.word "j",.eq,.number 0,.semi,.word "j",.word "<",
    .word "badValues",.dot,.word "length",.semi,.increment,.word "j",.rp,.lc,.word "if",.lp,
    .bang,.word "badValues",.lb,.word "j",.rb,.rp,.word "continue",.semi,
    .word "var",.word "label",.eq,.word "badValues",.lb,.word "j",.rb,.lb,.number 0,.rb,.semi,
    .word "var",.word "value",.eq,.word "badValues",.lb,.word "j",.rb,.lb,.number 1,.rb,.semi] ++
    throws ++ call "err" ++ [.word "value",.rp] ++ caught ++ [.comma,.word "Ctor",.dot,.word "name",.plus]) j
  let (_,l) ← string k
  let [] ← take [.plus,.word "label",.rp,.semi,.rc,.rc] l | none
  return .badInput true s

def level (name : String) : List Lexeme := [.lc,.word "name",.colon,.str (ascii name),.comma,
  .word "fn",.colon,.word "Object",.dot,.word name,.rc]

def forLevel (i name : String) : List Lexeme := [.word "for",.lp,.word "var",.word i,.eq,.number 0,
  .semi,.word i,.word "<",.word "integrityLevels",.dot,.word "length",.semi,.increment,.word i,.rp,
  .lc,.word "var",.word name,.eq,.word "integrityLevels",.lb,.word i,.rb,.semi]

def label (ts : Tokens) : Option Tokens := do
  let (_,t) ← string (← take [.comma,.word "label",.plus] ts)
  take [.rp,.semi] t

def absence (ts : Tokens) : Option (Bool × Tokens) := do
  let (b,t) ← boolean (← same (has "hasOwnProperty" [.word "err"]) ts)
  return (b,← label t)

def levels (ts : Tokens) : Option Program := do
  let k ← take ([.word "var",.word "integrityLevels",.eq,.lb] ++ level "preventExtensions" ++
    [.comma] ++ level "seal" ++ [.comma] ++ level "freeze" ++ [.rb,.semi] ++ loop "Ctor" ++
    forLevel "j" "level" ++ [.word "var",.word "label",.eq,.word "Ctor",.dot,.word "name",
      .plus,.str (ascii "/"),.plus,.word "level",.dot,.word "name",.semi]) ts
  let (s,t) ← newError "err" "Ctor" k
  let (b,u) ← absence t
  let (v,i) ← throwsCall "err" (← take [.word "level",.dot,.word "fn",.lp,.word "err",.rp,.semi] u)
  let (a,j) ← absence (← label i)
  let (w,r) ← throwsCall "obj" (← take ([.rc,.rc] ++ forLevel "k" "lvl" ++ [.word "var",.word "obj",
    .eq,.word "lvl",.dot,.word "fn",.lp,.lc,.rc,.rp,.semi]) j)
  last (← endLabel r "lvl")
  return .integrity s v w b a

def defineHead (name : String) : List Lexeme :=
  [.word "Object",.dot,.word "defineProperty",.lp,.word name,.comma,stk,.comma,.lc,
   .word "get",.colon,.word "function",.lp,.rp,.lc,.word "return"]

def attributes : List Lexeme :=
  [.word "enumerable",.colon,.word "false",.comma,.word "configurable",.colon,.word "true",
   .comma,.rc,.rp,.semi]

def own (ts : Tokens) : Option Program := do
  let (a,i) ← newError "withSetter" "Ctor" (← take [.word "var",.word "observed",.semi] ts)
  let ⟨.word "observed",false⟩::t ← take (defineHead "withSetter") i | none
  let (v,j) ← string (← take ([.semi,.rc,.comma,.word "set",.colon,.word "function",.lp,.word "v",.rp,
    .lc,.word "observed",.eq,.word "v",.semi,.rc,.comma] ++ attributes ++ call "withSetter") t)
  let (e,r) ← string (← same [.word "observed"] (← take [.rp,.semi] j))
  let (b,k) ← newError "withoutSetter" "Ctor" (← endLabel r)
  let ⟨.str _,false⟩::l ← take (defineHead "withoutSetter") k | none
  let (w,q) ← throwsCall "withoutSetter" (← take ([.semi,.rc,.comma] ++ attributes) l)
  last (← endLabel q)
  return .own a v e b w

def parse (ts : Tokens) : Option Program := do
  let t ← accessorHead .set ts
  match take (loop "Ctor") t with
  | some rest => omitted rest <|> own rest
  | none => levels t <|> nonString t

end JsProof.Test262.StackGuard

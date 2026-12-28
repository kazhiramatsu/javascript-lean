import Test262BlockKeysObserve

/-!
Closed Script grammars for a returning helper and a let-capture helper. The reader requires all checks, the tight return operand, both accessor bodies and the increment after each comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockKeys
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take numberToken textToken)
open FunctionNew.Read (Reader)
open Objects
open Objects.ForIn (Walk still start Visible)
open ForOf.Lexical (Memory Closure Answer collect)
open EditScripts (Realm ops)

def lex := AsyncFromSync.lexAll

namespace Read

def literal : Reader Literal
  | ⟨.word "undefined",_⟩::t => some (.undefined,t)
  | ⟨.number n,_⟩::t => some (.number n,t)
  | ⟨.str s,_⟩::t => some (.string s,t)
  | _ => none

def query : Query → List Lexeme
  | .length => [.dot,.word "length"]
  | .index n => [.lb,.number n,.rb]

/-- Every expected operand and message is read from the script. -/
def claims : List Query → Reader (List Claim)
  | [],t => some ([],t)
  | q::qs,t => do
    let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "subject"] t
    let (l,t) ← literal (← take (query q ++ [.comma]) t)
    let (msg,t) ← textToken (← take [.comma] t)
    let (cs,t) ← claims qs (← take [.rp,.semi] t)
    pure (⟨q,l,msg⟩::cs,t)

def queries : List Query := [.length,.index 0,.index 1,.index 2,.index 3]

def values : Nat → Reader (List Nat)
  | 0,_ => none
  | fuel+1,t => do
    let (n,t) ← numberToken t
    match t with
    | ⟨.rb,_⟩ :: t => pure ([n],t)
    | ⟨.comma,_⟩ :: t => do
      let (xs,t) ← values fuel t
      pure (n::xs,t)
    | _ => none

def fields : List String → Reader (List (String × Nat))
  | [],_ => none
  | name::more,t => do
    let (n,t) ← numberToken (← take [.word name,.colon] t)
    match t with
    | ⟨.rc,_⟩ :: t => pure ([(name,n)],t)
    | ⟨.comma,_⟩ :: t => do
      let (xs,t) ← fields more t
      pure ((name,n)::xs,t)
    | _ => none

def input : Reader Input
  | ⟨.lb,_⟩ :: ⟨.rb,_⟩ :: t => some (.dense [],t)
  | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: t => some (.record [],t)
  | ⟨.lb,_⟩ :: t => do
    let (xs,t) ← values 3 t
    pure (.dense xs,t)
  | ⟨.lc,_⟩ :: t => do
    let (xs,t) ← fields ["x","y","zoom"] t
    pure (.record xs,t)
  | _ => none

def rounds : Nat → Reader (List Round)
  | 0,t => some ([],t)
  | n+1,t => do
    let (x,t) ← input (← take [.word "subject",.eq,.word "props",.lp] t)
    let (cs,t) ← claims queries (← take [.rp,.semi] t)
    let (rs,t) ← rounds n t
    pure (⟨x,cs⟩::rs,t)

def loop (v : String) : List Lexeme :=
  [.word "for",.lp,.word "let",.word v,.word "in",.word "x",.rp]

def props : Reader Program := fun t => do
  let t ← take [.word "var",.word "array",.eq,.lb,.rb,.semi] t
  let t ← take (loop "p") t
  let t ← take [.word "array",.dot,.word "push",.lp,.word "p",.rp,.semi] t
  let t ← take [.word "array",.semi,.rc,.word "var",.word "subject",.semi]
    (← AsyncFromSync.start "return" t)
  let (rs,t) ← rounds 4 t
  pure (.props rs,t)

def mixed : Reader Program := fun t => do
  let (a,t) ← numberToken (← take [.word "fn",.lp,.lc,.word "a",.colon,.lb] t)
  let (b,t) ← numberToken (← take [.rb,.comma,.word "b",.colon] t)
  let (c,t) ← numberToken (← take [.comma,.word "c",.colon,.lc,.word "v",.colon] t)
  let t ← take [.rc,.comma,.word "get",.word "d",.lp,.rp,.lc,.rc,
    .comma,.word "set",.word "e",.lp,.word "x",.rp,.lc,.rc,.rc,.rp,.semi] t
  pure (.captures a b c,t)

def captures : Reader Program := fun t => do
  let t ← take [.word "let",.word "a",.eq,.lb,.rb,.semi] t
  let t ← take (loop "p") t
  let t ← take [.lc,.word "a",.dot,.word "push",.lp,.word "function",.lp,.rp,.lc] t
  let t ← take [.word "p",.semi,.rc,.rp,.semi,.rc] (← AsyncFromSync.start "return" t)
  let t ← take [.word "let",.word "k",.eq,.number 0,.semi] t
  let t ← take (loop "q") t
  let t ← take [.lc,.word "assert",.dot,.word "sameValue",.lp,.word "q",.comma,
    .word "a",.lb,.word "k",.rb,.lp,.rp,.rp,.semi,.increment,.word "k",.semi,.rc,.rc] t
  mixed t

def script : Reader Program := fun t => do
  let t ← take [.word "function"] t
  match t with
  | ⟨.word "props",_⟩::t => props (← take [.lp,.word "x",.rp,.lc] t)
  | ⟨.word "fn",_⟩::t => captures (← take [.lp,.word "x",.rp,.lc] t)
  | _ => none

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,source,ok⟩ := unpack ok
    cases tail with
    | nil => cases ok; exact source
    | cons => cases ok
  · exact fun ok => repack ok rfl

end JsProof.Test262.BlockKeys

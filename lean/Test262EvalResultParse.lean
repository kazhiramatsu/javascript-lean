import Test262EvalResultSequence
import Test262FunctionNewRead
import Test262ForInGuardLex

/-!
Outer Script parser. Direct guards consume the entire throw path, including the exact argument in its duplicated eval when present. The single try shape has a catch binding e that never escapes. Commands end with a checked result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalResult
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)

open AnnexEval (Reader)
open AsyncFromSync (take tight textToken numberToken)
open FunctionNew.Read (guardEnd failure)
open ForInGuard (ne)

def lex := ForInGuard.lex

namespace Read

def atom : Reader Atom
  | ⟨.number n,_⟩ :: ts => some (.number n,ts)
  | ⟨.word "true",_⟩ :: ts => some (.boolean true,ts)
  | ⟨.word "false",_⟩ :: ts => some (.boolean false,ts)
  | ⟨.str t,_⟩ :: ts => some (.text t,ts)
  | ⟨.word "null",_⟩ :: ts => some (.null,ts)
  | ⟨.word "undefined",_⟩ :: ts => some (.undef,ts)
  | ts => do
    let (x,t) ← Inner.slot ts
    pure (.read x,t)

def spelling : Atom → Lexeme
  | .number n => .number n
  | .boolean false => .word "false"
  | .boolean true => .word "true"
  | .text t => .str t
  | .null => .word "null"
  | .undef => .word "undefined"
  | .read x => .word x.spelling

def operand : Reader Operand
  | ⟨.lc,_⟩ :: ts => do pure (.new .ordinary,← take [.rc] ts)
  | ⟨.word "new",_⟩ :: ⟨.word "Number",_⟩ :: ts => do
    let (n,ts) ← numberToken (← take [.lp] ts)
    pure (.new (.numeric n),← take [.rp] ts)
  | ⟨.word "new",_⟩ :: ⟨.word "Boolean",_⟩ :: ts => do
    let (b,ts) ← AsyncFromSync.booleanToken (← take [.lp] ts)
    pure (.new (.boolean b),← take [.rp] ts)
  | ⟨.word "new",_⟩ :: ⟨.word "String",_⟩ :: ts => do
    let (text,ts) ← textToken (← take [.lp] ts)
    pure (.new (.string text),← take [.rp] ts)
  | ts => do
    let (v,ts) ← atom ts
    pure (.value v,ts)

def declare : Reader Command := fun ts => do
  let (name,ts) ← Inner.slot ts
  match ts with
  | ⟨.semi,_⟩ :: ts => pure (.declare name none,ts)
  | _ => do
    let (rhs,ts) ← operand (← take [.eq] ts)
    pure (.declare name (some rhs),← take [.semi] ts)

def assign : Reader Command := fun ts => do
  let (name,ts) ← Inner.slot ts
  let (rhs,ts) ← operand (← take [.eq] ts)
  pure (.set name rhs,← take [.semi] ts)

def direct : Reader Command := fun ts => do
  let (arg,ts) ← atom (← take [.lp,.word "eval",.lp] ts)
  let (expected,ts) ← atom (← take [.rp,ne] ts)
  let call : List Lexeme := [.word "eval",.lp,spelling arg,.rp]
  let ts ← guardEnd ([.plus,.lp] ++ call ++ [.rp]) ts <|>
    guardEnd (.plus :: call) ts <|> guardEnd [.plus,.lp,.word "x",.rp] ts
  pure (.test ⟨.guardIf,arg,expected⟩,ts)

def indirect : Reader Command := fun ts => do
  let (arg,ts) ← atom (← take [.dot,.word "sameValue",.lp,.lp,.number 0,.comma,
    .word "eval",.rp,.lp] ts)
  let (expected,ts) ← atom (← take [.rp,.comma] ts)
  let (message,ts) ← match ts with
    | ⟨.comma,_⟩ :: more => do
      let (t,more) ← textToken more
      pure (some t,more)
    | ts => pure (none,ts)
  pure (.test ⟨.sameValue message,arg,expected⟩,← take [.rp,.semi] ts)

def handler : Reader Command := fun ts => do
  let (arg,ts) ← atom (← take [.lc,.word "eval",.lp] ts)
  let ts ← failure [.plus,.lp,.word "eval",.lp,spelling arg,.rp,.rp] (← take [.rp,.semi] ts)
  let (n,ts) ← numberToken (← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,
    .word "if",.lp,.word "e",ne] ts)
  let ts ← guardEnd [.plus,.lp,.word "e",.rp] ts
  pure (.test ⟨.caught,arg,.number n⟩,← take [.rc] ts)

def command : Reader Command
  | ⟨.word "var",_⟩ :: ts => declare ts
  | ⟨.word "if",_⟩ :: ts => direct ts
  | ⟨.word "assert",_⟩ :: ts => indirect ts
  | ⟨.word "try",_⟩ :: ts => handler ts
  | ts => assign ts

def endsInCheck : Command → Bool
  | .test _ => true
  | _ => false

def commands : Nat → Tokens → Option (List Command)
  | 0,_ => none
  | n+1,ts => do
    let (c,ts) ← command ts
    match ts with
    | [] =>
      guard (endsInCheck c)
      pure [c]
    | more => pure (c :: (← commands n more))

end Read

def parse (ts : Tokens) : Option Program := do
  pure ⟨← Read.commands (ts.length + 1) ts⟩

theorem parse_iff {ts p} :
    parse ts = some p ↔ Read.commands (ts.length + 1) ts = some p.commands := by
  constructor
  · intro ok
    obtain ⟨cmds,h,ok⟩ := unpack ok
    cases ok
    exact h
  · intro ok
    exact repack ok rfl

end JsProof.Test262.EvalResult

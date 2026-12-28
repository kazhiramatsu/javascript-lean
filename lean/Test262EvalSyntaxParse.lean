import Test262EvalSyntaxSequence
import Test262ClassicForLabelRead
import Test262FunctionNewRead

/-!
The Script reader consumes guard and helper checks, nested loops, pending assignment, declaration and named invocation including the unreachable sentinel throw paths. All arguments are scanned from the actual string values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalSyntax
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take finish tight textToken numberToken)
open EvalResult (Site Engine Performs)
open JumpEval (realm allocateError)
open GeneratorMeta (World poisonCall)

open FunctionNew.Read (Reader failure guardEnd)
open ForInGuard (ne)

def lex := ClassicForLabel.lex

namespace Read

def indirect : List Lexeme := [.lp,.number 0,.comma,.word "eval",.rp]

def invoke (route : Bool) : Reader Text := fun ts => do
  let ts ← take (if route then [.word "eval"] else indirect) ts
  let (text,ts) ← textToken (← take [.lp] ts)
  pure (text,← take [.rp,.semi] ts)

def loopHead (name : String) (ts : Tokens) :=
  take [.word "for",.lp,.word "var",.word name,.eq,.number 0,.semi,
    .word name,.word "<=",.number 1,.semi,.word name,.increment,.rp,.lc] ts

def caught (suffix : List Lexeme) (ts : Tokens) : Option Tokens := do
  let ts ← failure suffix ts
  let ts ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "if",.lp,.lp,
    .word "e",.word "instanceof",.word "SyntaxError",.rp,ne,.word "true"] ts
  let ts ← guardEnd [.plus,.lp,.word "e",.rp] ts <|> guardEnd [.plus,.word "e"] ts
  take [.rc] ts

def ordinary : Reader Task := fun ts => do
  let ts ← take [.word "try",.lc] ts
  let (site,text,ts) ← match ts with
    | ⟨.word "for",_⟩ :: _ => do
      let (arg,ts) ← invoke true (← loopHead "j" (← loopHead "i" ts))
      pure (Shell.nested,arg,← take [.rc,.rc] ts)
    | ts => do
      let (arg,ts) ← invoke true ts
      pure (Shell.guardIf,arg,ts)
  let ts ← caught [.plus,.lp,.word "eval",.lp,.str text,.rp,.rp] ts
  pure (⟨site,true,text⟩,ts)

def named : Reader Task := fun ts => do
  let (text,ts) ← invoke true (← take [.word "function",.word "f",.lp,.rp,.lc] ts)
  let ts ← take [.rc,.semi,.word "try",.lc,.word "f",.lp,.rp,.semi] ts
  pure (⟨.named,true,text⟩,← caught [.plus,.lp,.word "f",.lp,.rp,.rp] ts)

def target : Reader Task := fun ts => do
  let ts ← take [.word "var",.word "value",.semi,.word "try",.lc,.word "value",.eq] ts
  let (text,ts) ← invoke false ts
  pure (⟨.target,false,text⟩,← caught [.plus,.word "value"] ts)

def helper : Reader Task := fun ts => do
  let ts ← take [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma,
    .word "function",.lp,.rp,.lc] ts
  let (task,ts) ← match ts with
    | ⟨.word "for",_⟩ :: _ => do
      let (arg,ts) ← invoke false (← loopHead "i" ts)
      let ts ← failure [] (← take [.rc] (← failure [] ts))
      pure (Task.mk .localLoop false arg,ts)
    | ⟨.word "eval",_⟩ :: _ => do
      let (arg,ts) ← invoke true ts
      pure (Task.mk .helper true arg,ts)
    | ts => do
      let (arg,ts) ← invoke false ts
      pure (Task.mk .helper false arg,ts)
  pure (task,← take [.rc,.rp,.semi] ts)

def task : Reader Task
  | ts@(⟨.word "assert",_⟩ :: _) => helper ts
  | ts@(⟨.word "function",_⟩ :: _) => named ts
  | ts@(⟨.word "var",_⟩ :: _) => target ts
  | ts => ordinary ts

def tasks : Nat → Tokens → Option (List Task)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,ts => do
    let (p,ts) ← task ts
    pure (p :: (← tasks n ts))

def script (ts : Tokens) : Option Program := do
  let (declared,ts) ← match ts with
    | ⟨.word "var",_⟩ :: ⟨.word "x",_⟩ :: ⟨.semi,_⟩ :: ts => pure (true,ts)
    | other => pure (false,other)
  let probes ← tasks (ts.length + 1) ts
  guard ((probes.filter (fun p => p.site = .named)).length ≤ 1)
  guard ((probes.filter (fun p => p.site = .target)).length ≤ 1)
  pure ⟨declared,probes⟩

end Read

def parse := Read.script

end JsProof.Test262.EvalSyntax

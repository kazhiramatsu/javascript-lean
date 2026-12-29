import Test262AnnexLocalRun
import Test262AnnexBindingBodyRead
import Test262TemplateValuesLex

/-!
A closed grammar for six classes of sloppy Scripts. The let declaration in the switch is terminated by a line break. The host Script is an actual string literal and its complete contents are handled in execute.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexLocal
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get invoke)
open AnnexBarrier (Layer Eligible Entered Cell names prepare enterBlock enter_iff prepare_iff)
open LexicalInit (Store reserve install initialized)

open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take numberToken textToken)
open AnnexEval (Reader functionBody)
open AnnexBinding (claim voidBranch)

abbrev lex := TemplateValues.lex

def callArguments := claim [.word "arguments",.lp,.rp]
def typeArguments := claim [.word "typeof",.word "arguments"]
def declareArguments := take [.word "function",.word "arguments",.lp,.rp,.lc,.rc]

def procedure (parameters : List Lexeme) : Reader (List Literal) := fun ts => do
  let t ← take [.lp,.word "function",.lp] ts
  let t ← take (parameters ++ [.rp,.lc]) t
  let (a,t) ← claim [.word "arguments",.dot,.word "toString",.lp,.rp] t
  let (b,t) ← callArguments (← take [.lc] t)
  let (c,t) ← callArguments (← declareArguments t)
  let (d,t) ← typeArguments (← take [.rc] t)
  pure ([a,b,c,d],← take [.rc,.lp,.rp,.rp,.semi] t)

def special : Reader Program := fun ts => do
  let (a,t) ← procedure [] ts
  let (b,t) ← procedure [.word "x"] t
  let (c,t) ← procedure [.word "...",.word "_"] t
  let t ← take [.lp,.word "function",.lp,.word "arguments",.rp,.lc] t
  let (l,t) ← typeArguments t
  let t ← declareArguments (← take [.lc] t)
  let (r,t) ← typeArguments (← take [.rc] t)
  let (n,t) ← numberToken (← take [.rc,.lp] t)
  pure (⟨.arguments n,a ++ b ++ c ++ [l,r]⟩,← take [.rp,.rp,.semi] t)

def twoLevels : Reader Program := fun ts => do
  let t ← take [.word "function",.word "g",.lp,.rp,.lc,.lc] ts
  let (.number a,t) ← functionBody t | none
  let (.number b,t) ← functionBody (← take [.lc] t) | none
  let (v,t) ← claim [.word "f",.lp,.rp] (← take [.rc,.rc] t)
  pure (⟨.enclosed a b,[v]⟩,← take [.rc,.word "g",.lp,.rp,.semi] t)

def monitor (name : String) :=
  take [.word "try",.lc,.word "f",.semi,.rc,.word "catch",.lp,.word "exception",.rp,.lc,
    .word name,.eq,.word "exception",.semi,.rc]

def guardedReads : Reader Program := fun ts => do
  let t ← take [.word "var",.word "err1",.comma,.word "err2",.semi] ts
  let t ← monitor "err1" (← take [.lp,.word "function",.lp,.rp,.lc] t)
  let (form,t) ← voidBranch t
  let t ← monitor "err2" t
  let (a,t) ← claim [.word "err1"] (← take [.rc,.lp,.rp,.rp,.semi] t)
  let (b,t) ← claim [.word "err2"] t
  pure (⟨.guarded form,[a,b]⟩,t)

def declareA := take [.word "function",.word "a",.lp,.rp,.lc,.rc]

def both : Reader Program := fun ts => do
  let t ← declareA (← declareA (← take [.lc] ts))
  pure (⟨.duplicate false,[]⟩,← take [.rc] t)

def neither : Reader Program := fun ts => do
  let ⟨.word "switch",true⟩::t ← take [.word "let",.word "x"] ts | none
  let t ← declareA (← take [.lp,.word "x",.rp,.lc,.word "case",.number 1,.colon] t)
  let t ← declareA (← take [.word "case",.number 2,.colon] t)
  pure (⟨.duplicate true,[]⟩,← take [.rc] t)

def assertThrows (name : String) :=
  take [.word "assert",.dot,.word "throws",.lp,.word name,.comma,.word "function",.lp,.rp,.lc]

def crossing : Reader Program := fun ts => do
  let t ← take [.word "if",.lp,.word "true",.rp,.lc,.word "function",.word "test262Fn",.lp,.rp,
    .lc,.rc,.rc] ts
  let t ← assertThrows "SyntaxError" t
  let (text,t) ← textToken (← take [.word "$262",.dot,.word "evalScript",.lp] t)
  let t ← assertThrows "ReferenceError" (← take [.rp,.semi,.rc,.rp,.semi] t)
  let (_,t) ← textToken (← take [.word "x",.semi,.rc,.comma] t)
  pure (⟨.collision text,[]⟩,← take [.rp,.semi] t)

def readProgram (ts : Tokens) : Option (Program × Tokens) :=
  match ts with
  | ⟨.lp,_⟩::_ => special ts
  | ⟨.word "function",_⟩::_ => twoLevels ts
  | ⟨.word "var",_⟩::_ => guardedReads ts
  | ⟨.lc,_⟩::_ => both ts
  | ⟨.word "let",_⟩::_ => neither ts
  | ⟨.word "if",_⟩::_ => crossing ts
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.AnnexLocal

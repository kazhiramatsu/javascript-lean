import Test262ThisDynamicRun

/-!
Read a captured dynamically created function, top-level eval or an ordinary function with one or two eval observations. Only a freshly initialized alias of the intrinsic eval takes the indirect branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisDynamic
open GeneratorMeta (key ascii num str flag unpack repack)
open DescriptorScripts (Store V typeofValue)
open FunctionThis (initial)
open ThisForward (dispatch root Frame Site Reader)
open ThisNest (bare classified)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)

open AsyncFromSync (take start textToken)
open ThisForward (directive optionalMessage finishIf)

/-- The outer program can use escapes inside a dynamic source argument.
A token spelling a strict directive must still have the literal,
unescaped spelling, including both delimiters. -/
def part (line : Bool) (c : Char) (cs : Runtime.Input) :
    Option (Runtime.Lex.Part × Runtime.Input) := do
  let (p,tail) ← StringPair.part line c cs
  if let .symbol (.str s) := p then
    if s = ascii "use strict" then
      guard (cs.take 11 = bytes "use strict" ++ [c])
  pure (p,tail)

def lex (s : String) : Result Tokens :=
  match Numeral.Scanner.Stream.scan part (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "thisDynamic" "unsupported dynamic receiver token"

theorem scanned (tokens : lex s = .ok ts) :
    Numeral.Scanner.Stream.Scanned part false (bytes s) ts := by
  rw [lex] at tokens
  split at tokens
  next ok => cases tokens; exact Numeral.Scanner.Stream.sound ok
  next => cases tokens

def argumentOf (origin : Origin) : Reader Source := fun ts => do
  let (s,t) ← textToken (← take [.lp] ts)
  pure (⟨origin,s⟩,← take [.rp] t)

def maker : Reader Source
  | ⟨.word "Function",_⟩::t => argumentOf (.maker false) t
  | ⟨.word "new",_⟩::t => do argumentOf (.maker true) (← take [.word "Function"] t)
  | _ => none

def evaluated (alias : Bool) : Reader Source := fun ts => do
  if alias then argumentOf .alias (← take [.word "my_eval"] ts)
  else argumentOf .direct (← take [.word "eval"] ts)

def alias : Reader Bool
  | ⟨.word "var",_⟩::t => do
    pure (true,← take [.word "my_eval",.eq,.word "eval",.semi] t)
  | ts => some (false,ts)

def assertion (neg : Bool) :=
  take [.word "assert",.dot,.word (if neg then "notSameValue" else "sameValue"),.lp]

def close (ts : Tokens) := take [.rp,.semi] (optionalMessage ts)

abbrev Statement := Bool × Bool

def typeCheck : Reader Statement
  | ⟨.word "if",_⟩::t => do
    let t ← take [.lp,.word "f",.lp,.rp] t
    let (neg,t) ← match t with
      | ⟨.same,_⟩::rest => some (true,rest)
      | ⟨.word "!==",_⟩::rest => some (false,rest)
      | _ => none
    pure ((true,neg),← finishIf (← take [.str (ascii "undefined")] t))
  | ts => do
    let (neg,t) ← if let some t := assertion false ts then some (false,t)
      else do pure (true,← assertion true ts)
    let t ← take [.word "f",.lp,.rp,.comma,.str (ascii "undefined")] t
    pure ((false,neg),← close t)

def captured : Reader Program := fun ts => do
  let (src,t) ← maker (← take [.word "var",.word "f",.eq] ts)
  let ((guarded,different),t) ← typeCheck (← take [.semi] t)
  pure (⟨.script,none,guarded,⟨src,.tag different⟩,none⟩,t)

def top : Reader Program := fun ts => do
  let (indirect,t) ← alias ts
  let (src,t) ← evaluated indirect (← take [.word "if",.lp] t)
  let t ← finishIf (← take [.word "!==",.word "this"] t)
  pure (⟨.script,none,true,⟨src,.caller⟩,none⟩,t)

def compared : Reader Goal
  | ⟨.word "global",_⟩::t => some (.alias false,t)
  | ⟨.word "this",_⟩::t => some (.caller,t)
  | _ => none

def procedure : Reader Program := fun ts => do
  let t ← take [.word "var",.word "global",.eq,.word "this",.semi] ts
  let (force,t) ← directive (← take [.word "function",.word "testcase",.lp,.rp,.lc] t)
  let (indirect,t) ← alias t
  let (src,t) ← evaluated indirect (← assertion false t)
  let t ← take [.comma] t
  let (first,last,t) ← if indirect then do
      let (goal,t) ← compared t
      pure (goal,none,← close t)
    else do
      let t ← close (← take [.str (ascii "undefined")] t)
      let (other,t) ← evaluated false (← assertion true t)
      let t ← close (← take [.comma,.word "global"] t)
      pure (.tag false,some (Task.mk other (.alias true)),t)
  let t ← take [.rc,.word "testcase",.lp,.rp,.semi] t
  pure (⟨.declared force,none,false,⟨src,first⟩,last⟩,t)

end JsProof.Test262.ThisDynamic

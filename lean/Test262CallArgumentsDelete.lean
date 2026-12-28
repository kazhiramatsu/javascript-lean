import Test262CallArgumentsRun

/-!
Preserve line terminators at return, throw and postfix increment. U+00A0 is horizontal whitespace, including after a prior line break. Consume every guard and the literal diagnostic arguments without executing a failing branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallArguments
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken numberToken)
open FunctionNew.Read (Reader L dot guardEnd rejectIf failure)
open FunctionAlias.Read (textCheck numberCheck)
open GeneratorMeta (ascii unpack)
open ForInGuard (ne)

open JsProof.Test262.Runtime.Lex (Part)

def piece (line : Bool) (c : Char) (cs : List Char) : Option (Part × List Char) :=
  match c,cs with
  | '<','<'::_ | '<','='::_ | '<','!'::_ => none
  | '<',_ => some (.symbol (.word "<"),cs)
  | _,d::tail =>
    if c.toNat = 194 ∧ d.toNat = 160 then some (.space line,tail)
    else ForInGuard.piece line c cs
  | _,[] => ForInGuard.piece line c []

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (part,tail) ← piece line c cs
    let rest ← scan n part.after tail
    pure (part.emit line rest)

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "ordinaryArguments" "unsupported arguments token"

namespace Read

def ret (expr : L) (ts : Tokens) : Option Tokens := do
  take (expr ++ [.semi]) (← tight (← take [.word "return"] ts))

def start (params : L) :=
  take ([.word "function",.word "__func",.lp] ++ params ++ [.rp,.lc])

def call (args : L) : L := [.word "__func",.lp] ++ args ++ [.rp]

def observed (ask : Bool) (ts : Tokens) : Option Tokens := do
  if ask then ret [.word "arguments"] (← take [.word "delete",.word "arguments",.semi] ts)
  else ret [.word "delete",.word "arguments"] ts

def condition (all : Bool) (ts : Tokens) : Option Tokens := do
  let name := if all then "is_undef" else "was_del"
  let init := if all then "true" else "false"
  let ts ← take [.word "var",.word name,.eq,.word init,.semi,.word "for",.lp,.word "var",.word "i",
    .eq,.number 0,.semi,.word "i",.word "<",.word "arguments",.dot,.word "length",.semi,.word "i"] ts
  let ts ← take [.increment,.rp] (← tight ts)
  let del : L := [.word "delete",.word "arguments",.lb,.word "i",.rb,.semi]
  let ts ← if all then
      take ([.lc] ++ del ++ [.word name,.eq,.word name,.both,.lp,.word "typeof",.word "arguments",
        .lb,.word "i",.rb,.same,.str (ascii "undefined"),.rp,.semi,.rc,.semi]) ts
    else take ([.word name,.eq,.word name,.word "||"] ++ del) ts
  ret [.word name] ts

def deletion (isLoop flag : Bool) : Reader Program := fun ts => do
  let ts ← start [] ts
  let ts ← if isLoop then condition flag ts else observed flag ts
  let ts ← take [.rc] ts
  let ts ← if isLoop && flag then take [.semi] ts else pure ts
  let lead : L := if isLoop then [.bang] else if flag then [.word "typeof"] else []
  let tail : L := if !isLoop && flag then [ne,.str (ascii "object")] else []
  let (a,ts) ← textToken (← take ([.word "if",.lp] ++ lead ++ [.word "__func",.lp]) ts)
  let (b,ts) ← textToken (← take [.comma] ts)
  let (x,ts) ← numberToken (← take [.comma] ts)
  let (y,ts) ← numberToken (← take [.comma] ts)
  let ts ← guardEnd [] (← take ([.rp] ++ tail) ts)
  let p := if isLoop then Program.loop flag a b x y else Program.localBinding flag a b x y
  pure (p,ts)

def zero : L := [.word "arguments",.lb,.number 0,.rb]

def dropIndex : Reader Program := fun ts => do
  let ts ← start [.word "__arg"] ts
  let (w,ts) ← if let some t := take [.word "__arg",.eq] ts then do
      let (n,t) ← numberToken t
      pure (some n,← take [.semi] t)
    else pure (none,ts)
  let ts ← take ([.word "delete"] ++ zero ++ [.semi]) ts
  let ts ← rejectIf (zero ++ [ne,.word "undefined"]) [] ts
  let (r,ts) ← if let some t := take (zero ++ [.eq]) ts then do
      let (a,t) ← textToken t
      let (b,t) ← textToken (← take ([.semi,.word "if",.lp] ++ zero ++ [ne]) t)
      pure (some (a,b),← guardEnd [] t)
    else pure (none,ts)
  let (x,ts) ← numberToken (← take [.rc,.word "if",.lp,.word "__func",.lp] (← ret [.word "__arg"] ts))
  let (n,ts) ← numberToken (← take [.rp,ne] ts)
  pure (.dropped x w r n,← guardEnd (.plus :: call [.number x]) ts)

end Read

end JsProof.Test262.CallArguments

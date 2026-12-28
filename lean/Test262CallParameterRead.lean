import Test262CallParameterYield
import Test262AsyncFromSyncSyntax

/-!
Front end for a single closed call plus post-call assertions. Rest syntax uses a single ellipsis token, arrows and returned references enforce the line-terminator restriction, and .next() is required precisely at the generator invocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallParameter
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken numberToken)
open Destructuring (Reader)
open GeneratorMeta (ascii unpack repack)
open Values (Text)

abbrev lex := Destructuring.lexAll

namespace Read

def openCall : Reader Form
  | ⟨.lp,_⟩::⟨.lp,_⟩::ts => some (.arrow,ts)
  | ⟨.lp,_⟩::⟨.word "function",_⟩::⟨.lp,_⟩::ts => some (.expr false,ts)
  | ⟨.lp,_⟩::⟨.word "function",_⟩::⟨.star,_⟩::⟨.lp,_⟩::ts => some (.expr true,ts)
  | ⟨.word "function",_⟩::⟨.word "f",_⟩::⟨.lp,_⟩::ts => some (.decl false,ts)
  | ⟨.word "function",_⟩::⟨.star,_⟩::⟨.word "g",_⟩::⟨.lp,_⟩::ts => some (.decl true,ts)
  | _ => none

def openBody (f : Form) (ts : Tokens) : Option Tokens := do
  let ts ← take [.rp] ts
  if f.arrowFn then take [.arrow,.lc] (← tight ts) else take [.lc] ts

def close : Form → Tokens → Option Tokens
  | .arrow => take [.rc,.rp,.lp,.rp,.semi]
  | .expr false => take [.rc,.lp,.rp,.rp,.semi]
  | .expr true => take [.rc,.lp,.rp,.dot,.word "next",.lp,.rp,.rp,.semi]
  | .decl false => take [.rc,.word "f",.lp,.rp,.semi]
  | .decl true => take [.rc,.word "g",.lp,.rp,.dot,.word "next",.lp,.rp,.semi]

def capture (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word name,.eq,.word "function",.lp,.rp,.lc,.word "return"] ts
  take [.word "x",.semi,.rc] (← tight ts)

def checkStart := take [.word "assert",.dot,.word "sameValue",.lp]
def probe (x : String) : Reader Text := fun ts => do
  let (value,ts) ← textToken (← take [.word x,.lp,.rp,.comma] (← checkStart ts))
  pure (value,← take [.rp,.semi] ts)

def rest (early : Bool) : Reader Program := fun ts => do
  let (outer,ts) ← textToken (← take [.word "var",.word "x",.eq] ts)
  let ts ← take [.semi,.word "var",.word (firstName early),.comma,.word (lastName early),.semi] ts
  let (f,ts) ← openCall ts
  let ts ← if early then do
      let ts ← capture (firstName early) (← take [.word "_",.eq] ts)
      take [.comma] ts
    else pure ts
  let (code,ts) ← textToken (← take [.word "...",.lb,.word (slot early),.eq,
    .lp,.word "eval",.lp] ts)
  let dst := if early then lastName early else firstName early
  let ts ← capture dst (← take [.rp,.comma] ts)
  let ts ← openBody f (← take [.rp,.rb] ts)
  let ts ← if early then pure ts else finish (← capture (lastName early) ts)
  let (first,ts) ← probe (firstName early) (← close f ts)
  let (last,ts) ← probe (lastName early) ts
  pure (.rest f early outer code first last,ts)

def identifier (declared : Bool) : Reader Program := fun ts => do
  let (v,ts) ← numberToken (← take [.word "var",.word "yield",.eq] ts)
  let ts ← take [.semi,.word "var",.word "paramValue",.semi,
    .word "function",.star,.word "g",.lp,.rp,.lc] ts
  let ts ← if declared then take [.word "function",.word "f"] ts
    else take [.lp,.word "function"] ts
  let ts ← take [.lp,.word "x",.eq,.word "yield",.rp,.lc,
    .word "paramValue",.eq,.word "x",.semi] ts
  let ts ← close (if declared then .decl false else .expr false) ts
  let ts ← checkStart (← close (.decl true) ts)
  let (want,ts) ← numberToken (← take [.word "paramValue",.comma] ts)
  pure (.identifier declared v want,← take [.rp,.semi] ts)

end Read

def grammar (ts : Tokens) :=
  Read.rest false ts <|> Read.rest true ts <|>
  Read.identifier true ts <|> Read.identifier false ts

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← grammar ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ grammar ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨q,t⟩,hit,ok⟩ := unpack ok
    cases t with
    | nil => cases ok; exact hit
    | cons => cases ok
  · intro hit
    exact repack hit rfl

end JsProof.Test262.CallParameter

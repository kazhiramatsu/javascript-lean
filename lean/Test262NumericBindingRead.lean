import Test262NumericBindingProgram
import Test262BufferSlotsRead

/-!
Whole Script reading. Even the unreachable failure messages, callback tails, repeated method references and the catch binding are checked. The property helper cannot be selected by a script accepted as a simple test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericBinding
open JsProof.Values JsProof.Objects
open GeneratorMeta (World Store hidden fn key poisonCall unpack repack)

open JsProof.Test262.Runtime (Lexeme Tokens Input)
open BufferSlots.Read (take finish)

namespace Read
abbrev Terms := List Lexeme
abbrev Parser (A : Type) := Tokens → Option (A × Tokens)

/-- In this subset .bang denotes a single strict-inequality operator.
Plain !, != and split operator spellings are unsupported. -/
def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'!'::'='::'='::tail => do
      return ⟨.bang,line⟩ :: (← scan n false tail)
  | _+1,_,'!'::_ => none
  | n+1,line,x::xs => do
      let (p,tail) ← Runtime.Lex.read false line x xs
      let rem ← scan n p.after tail
      return p.emit line rem

def named : Parser Native
  | ⟨.word "isFinite",_⟩::ts => some (.finite,ts)
  | ⟨.word "isNaN",_⟩::ts => some (.nan,ts)
  | ⟨.word "parseInt",_⟩::ts => some (.integer,ts)
  | ⟨.word "parseFloat",_⟩::ts => some (.float,ts)
  | _ => none

def literal (s : Text) : Option Native :=
  [Native.finite,.nan,.integer,.float].find? (fun k => k.text == s)

def message : Parser Text
  | ⟨.str s,_⟩::ts => some (s,ts)
  | _ => none

def fail (arg : Terms) (ts : Tokens) : Option Tokens := do
  let ⟨.word "throw",_⟩::⟨.word "new",false⟩::ts := ts | none
  let (_,ts) ← message (← take [.word "Test262Error",.lp] ts)
  let ts ← if arg = [] then pure ts else take ([.plus,.lp] ++ arg ++ [.rp]) ts
  take [.rp,.semi] ts

def check (arg : Terms) (expected : String) (actual : Terms) (ts : Tokens) : Option Tokens := do
  let ts ← take (arg ++ [.bang,.word expected,.rp,.lc]) ts
  take [.rc] (← fail actual ts)

def same : Terms := [.word "assert",.dot,.word "sameValue",.lp]

def assertion (arg : Terms) (expected : String) (ts : Tokens) : Option Tokens := do
  finish (← take (arg ++ [.comma,.word expected]) ts)

def descriptor (ts : Tokens) : Option Program := do
  let (s,ts) ← message (← take [.word "verifyPrimordialCallableProperty",.lp,.word "this",.comma] ts)
  let k ← literal s
  let (name,ts) ← message (← take [.comma] ts)
  let ⟨.comma,_⟩::⟨.number n,_⟩::⟨.rp,_⟩::⟨.semi,_⟩::[] := ts | none
  guard (n < 2^32)
  return .descriptor k name n

def own (ts : Tokens) : Option Program := do
  let (k,ts) ← named (← take [.word "Object",.dot,.word "prototype",.dot,.word "hasOwnProperty",
    .dot,.word "call",.lp] ts)
  let [] ← assertion [.comma,.str (BufferSlots.Read.ascii "prototype"),.rp] "false" ts | none
  return .simple k .own

def prototype (direct : Bool) (ts : Tokens) : Option Program := do
  let (k,t) ← named ts
  let tail : Terms := [.dot,.word "prototype"]
  let [] ← if direct then assertion tail "undefined" t
    else check tail "undefined" (.word k.name :: tail) t | none
  return .simple k .prototype

def loop (direct : Bool) (ts : Tokens) : Option Program := do
  let get : Terms := [.word "this",.dot,.word "propertyIsEnumerable",.lp]
  let (s,ts) ← message (← take get ts)
  let k ← literal s
  let ts ← if direct then assertion [.rp] "false" ts
    else check [.rp] "false" (get ++ [.str s,.rp]) ts
  let ts ← take [.word "var",.word "result",.eq,.word "true",.semi,
    .word "for",.lp,.word "var",.word "p",.word "in",.word "this",.rp,.lc,
    .word "if",.lp,.word "p",.same,.str s,.rp,.lc,.word "result",.eq,.word "false",.semi,
    .rc,.rc] ts
  let [] ← if direct then assertion (same ++ [.word "result"]) "true" ts
    else check [.word "if",.lp,.word "result"] "true" [] ts | none
  return .simple k .loop

def reject (ts : Tokens) : Option Program := do
  let ⟨.arrow,false⟩::ts ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",
    .comma,.lp,.rp] ts | none
  let (k,ts) ← named (← take [.lc,.word "new"] ts)
  let ⟨.word "throw",_⟩::⟨.word "new",false⟩::ts ← take [.lp,.rp,.semi] ts | none
  let [] ← take [.word "Test262Error",.lp,.rp,.semi,.rc,.rp,.semi] ts | none
  return .simple k .newCall

def caught (ts : Tokens) : Option Program := do
  let (k,ts) ← named (← take [.word "try",.lc,.word "new"] ts)
  let ts ← fail [.word "new",.word k.name,.lp,.rp] (← take [.lp,.rp,.semi] ts)
  let ts ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "if",.lp] ts
  let ts ← check [.lp,.word "e",.word "instanceof",.word "TypeError",.rp] "true" [.word "e"] ts
  let [] ← take [.rc] ts | none
  return .simple k .tryNew

end Read

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match Read.scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "numeric-binding" "unsupported token"

def parse (ts : Tokens) : Option Program := do
  if let some tail := take Read.same ts then
    Read.prototype true tail <|> Read.own tail <|> Read.loop true tail
  else if let some tail := take [.word "if",.lp] ts then
    Read.prototype false tail <|> Read.loop false tail
  else Read.descriptor ts <|> Read.reject ts <|> Read.caught ts

end JsProof.Test262.NumericBinding

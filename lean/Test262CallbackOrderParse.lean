import Test262CallbackOrderStringify

/-!
Require dense nonempty arrays, the exact relational and abstract-equality branches, the inherited method calls, both comparison operands and the full throw message expression. Elisions and a line break after return are unsupported.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallbackOrder
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight textToken numberToken)
open FunctionNew.Read (Reader L dot guardEnd)
open GeneratorMeta (ascii unpack repack)
open ForInGuard (ne)

def piece (line : Bool) : Char → List Char → Option (Runtime.Lex.Part × List Char)
  | '=', '='::'='::_ => none
  | '=', '='::cs => some (.symbol (.word "=="),cs)
  | '>', cs => some (.symbol (.word ">"),cs)
  | '<', cs => some (.symbol (.word "<"),cs)
  | '!', '='::'='::cs => some (.symbol ne,cs)
  | c,cs => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (part,tail) ← piece line c cs
    let rest ← scan n part.after tail
    pure (part.emit line rest)

def lex (src : String) : JsProof.Result Tokens :=
  let cs := bytes src
  match scan (cs.length+1) false cs with
  | some tokens => .ok tokens
  | none => JsProof.reject "compare" "unsupported array comparator token"

namespace Read

def list : Nat → Reader (List Nat)
  | 0,_ => none
  | _+1,⟨.number n,_⟩::⟨.rb,_⟩::ts => some ([n],ts)
  | fuel+1,⟨.number n,_⟩::⟨.comma,_⟩::ts => do
    let (ns,ts) ← list fuel ts
    pure (n::ns,ts)
  | _,_ => none

def array (ts : Tokens) := do list ts.length (← take [.lb] ts)

def condition (op : String) (result : L) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "if",.lp,.word "x",.word op,.word "y",.rp,.lc,.word "return"] ts
  take (result ++ [.semi,.rc]) (← tight ts)

def display : L := [.dot,.word "toString",.lp,.rp]

def script : Reader Program := fun ts => do
  let (ns,ts) ← array (← take [.word "var",.word "__arr",.eq] ts)
  let ts ← take [.semi,.word "__arr",.dot,.word "sort",.lp,.word "function",
    .lp,.word "x",.comma,.word "y",.rp,.lc] ts
  let ts ← condition ">" [.minus,.number 1] ts
  let ts ← condition "<" [.number 1] ts
  let ts ← condition "==" [.number 0] ts
  let call : L := .word "__arr" :: display
  let (ys,ts) ← array (← take ([.rc,.rp,.semi,.word "if",.lp] ++ call ++ [ne]) ts)
  pure (⟨ns,ys⟩,← guardEnd (.plus::call) (← take display ts))

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨q,t⟩,hit,ok⟩ := unpack ok
    cases t with
    | nil => cases ok; exact hit
    | cons => cases ok
  · intro hit
    exact repack hit rfl

end JsProof.Test262.CallbackOrder

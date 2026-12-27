import Test262AsyncNativeModel

/-!
Positive synchronous Scripts. Both the callback and the harness must finish exactly where the source says. Optional labels are inert primitive strings. No proxy traps, global replacements, or shadowed constructors are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncNative
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := AsyncFromSync.lexAll

def primitiveOrObject : Tokens → Option (Receiver × Tokens)
  | ⟨.word "undefined",_⟩ :: ts => some (.undef,ts)
  | ⟨.word "null",_⟩ :: ts => some (.null,ts)
  | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: ts => some (.obj .ordinary,ts)
  | ts => do
    let ts ← take [.word "new",.word "Proxy",.lp,.lc,.rc,.comma,.lc,.rc,.rp] ts
    pure (.obj (.proxy .ordinary),ts)

def harness : List Lexeme :=
  [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.word "function",
   .lp,.rp,.lc]

def method : List Lexeme :=
  [.word "Function",.dot,.word "prototype",.dot,.word "toString"]

def tail (ts : Tokens) : Option Unit := do
  let ts ← take [.semi,.rc] ts
  let rest := match ts with
    | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: rest => rest
    | _ => ts
  let [] ← take [.rp,.semi] rest | none
  pure ()

def direct (input : Tokens) : Option Path := do
  let ts ← take (harness ++ method ++ [.dot,.word "call",.lp]) input
  let (arg,ts) ← primitiveOrObject ts
  tail (← take [.rp] ts)
  return .direct arg

def convert (input : Tokens) : Option Path := do
  let ts ← take ([.word "var",.word "obj",.eq,.lc,.word "toString",.colon] ++ method ++
    [.rc,.semi] ++ harness ++ [.word "String",.lp,.word "obj",.rp]) input
  tail ts
  return .stringHint

def parse (ts : Tokens) : Option Path := direct ts <|> convert ts

def check (p : Path) : Bool :=
  decide (observe p = some (p.enter ++ [.caught]))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.receiver.callable = false ∧ run p = (.typeError,p.enter) ∧
    observe p = some (p.enter ++ [.caught])

theorem pass {src header body : String} {ts : Tokens} {p : Path}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) := by
  have observed : observe p = some (p.enter ++ [.caught]) := of_decide_eq_true ok
  have absent := (observed_iff.mp observed).1
  exact ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,absent,
    by rw [run,error_iff.mpr absent],observed⟩

theorem Pass.replay {strict effective} (h : Pass strict effective) :
    ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,lex,read,_,_,caught⟩ := h
  exact ⟨ts,p,lex,read,decide_eq_true caught⟩

end JsProof.Test262.AsyncNative

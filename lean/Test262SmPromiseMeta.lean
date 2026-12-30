import Test262SmPromiseMetaSpecies
import Test262AsyncFromSyncSyntax

/-!
Unmodified observable calls in order. Expectation operands are read independently of the heap computation. No reassignment of Promise, Symbol, or the descriptor is in the grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmPromiseMeta
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take numberToken booleanToken textToken)
open GeneratorMeta (ascii)

def lex := AsyncFromSync.lexAll

def same : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]
def keys : List Lexeme := [.word "Object",.dot,.word "keys",.lp,.word "Promise"]
def length : List Lexeme := [.rp,.dot,.word "length",.comma]
def symbol : List Lexeme := [.word "Symbol",.dot,.word "species"]
def tailTokens : List Lexeme := [.rp,.semi]

def parse (ts : Tokens) : Option Program := do
  let ts ← take same ts
  if let some rest := take keys ts then
    let (n,rest) ← numberToken (← take length rest)
    let (m,rest) ← numberToken (← take (tailTokens ++ same ++ keys ++
      [.dot,.word "prototype"] ++ length) rest)
    let [] ← take tailTokens rest | none
    return .keys n m
  let ts ← take ([.word "Promise",.lb] ++ symbol ++ [.rb,.comma,.word "Promise"] ++
    tailTokens ++ [.word "let",.word "prop",.eq,.word "Object",.dot,
      .word "getOwnPropertyDescriptor",.lp,.word "Promise",.comma] ++ symbol ++ tailTokens) ts
  let (g,ts) ← booleanToken (← take (same ++ [.str (ascii "get"),.word "in",.word "prop",.comma]) ts)
  let (f,ts) ← textToken (← take (tailTokens ++ same ++
      [.word "typeof",.word "prop",.dot,.word "get",.comma]) ts)
  let (s,ts) ← booleanToken (← take (tailTokens ++ same ++
      [.str (ascii "set"),.word "in",.word "prop",.comma]) ts)
  let ts ← take (tailTokens ++ same ++ [.word "prop",.dot,.word "set",.comma]) ts
  match ts with
  | [⟨.word "undefined",_⟩,⟨.rp,_⟩,⟨.semi,_⟩] => some (.descriptor g f s true)
  | [⟨.word "null",_⟩,⟨.rp,_⟩,⟨.semi,_⟩] => some (.descriptor g f s false)
  | _ => none
def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmPromiseMeta

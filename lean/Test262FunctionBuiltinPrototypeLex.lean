import Test262FunctionBuiltinPrototypeInventory

/-! A shared lexer for the two closed surveys. Label every nonstandard
token with a string the ordinary identifier reader cannot produce. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBuiltinPrototype
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)

def lt : Lexeme := .word "#lt"
def ge : Lexeme := .word "#ge"

def piece (line : Bool) (c : Char) (cs : Input) :
    Option (JsProof.Test262.Runtime.Lex.Part × Input) :=
  match c,cs with
  | '<',_ => some (.symbol lt,cs)
  | '>', '='::rest => some (.symbol ge,rest)
  | '?',_ => some (.symbol (.word "?"),cs)
  | _,_ => JsProof.Test262.Runtime.Lex.read false line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
def plain (s : String) := (bytes s).all fun c => decide (c.toNat ≠ 92)
def lexAll (s : String) : JsProof.Result Tokens :=
  if plain s then SmScanner.lex scheme s else JsProof.reject "functionBuiltinPrototype" "escape"

theorem lexed {s ts} (spelling : plain s = true) (ok : SmScanner.lex scheme s = .ok ts) :
    lexAll s = .ok ts := by rw [lexAll,ite_eq_left spelling,ok]

def take : List Lexeme → Tokens → Option Tokens
  | [],t => some t
  | k::ks,t::ts => if k = t.lexeme then take ks ts else none
  | _,_ => none

def ids : List String → List Lexeme
  | [] => []
  | [s] => [.word s]
  | s::ss => .word s::.comma::ids ss

def array (name : String) (xs : List String) :=
  take ([.word "var",.word name,.eq,.lb] ++ ids xs ++ [.rb])

def ctors (t : Tokens) : Option Tokens := do
  let t ← array "builtin_ctors" (roots.map Tag.name) t
  take [.dot,.word "concat",.lp,.word "nativeErrors",.rp,.semi] t

def funcs (t : Tokens) : Option Tokens := do
  take [.semi] (← array "builtin_funcs" functions t)

def header (name : String) :=
  take [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i",lt,
    .word name,.dot,.word "length",.semi,.word "i",.increment,.rp,.lc]

def collect (name : String) := take [.word "var",.word "names",.eq,.word "Object",.dot,
  .word "getOwnPropertyNames",.lp,.word name,.rp,.semi]

def functionTest (n : String) :=
  take [.word "if",.lp,.word "typeof",.word n,.same,.str (ascii "function"),.rp]

def same (t : Tokens) := take [.word "assert",.dot,.word "sameValue",.lp] t

def text : Tokens → Option (Text × Tokens)
  | ⟨.str s,_⟩::t => some (s,t)
  | _ => none

end JsProof.Test262.FunctionBuiltinPrototype

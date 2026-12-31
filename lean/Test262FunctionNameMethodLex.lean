import Test262FunctionNameMethodPlan

/-! The template skeleton has four dedicated slot kinds. Its prefix
hole requires a trailing horizontal separator. A tight occurrence of
the following key excludes the async line-terminator split. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameMethod
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameProperty (Name methods symbols Spells)
open FunctionMetadata (Role Label Resolved)
open Objects.RegExpDisplay (Original Render)

def eqTest : Lexeme := .word "#loose"
def eitherTest : Lexeme := .word "#or"

def piece (line : Bool) (c : Char) (cs : Input) :
    Option (JsProof.Test262.Runtime.Lex.Part × Input) :=
  match c,cs with
  | '=', '='::'='::_ => FunctionNameProperty.piece line c cs
  | '=', '='::rest => some (.symbol eqTest,rest)
  | '|', '|'::'='::_ => none
  | '|', '|'::rest => some (.symbol eitherTest,rest)
  | _,_ => FunctionNameProperty.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev plain := FunctionNameFor.plain
def lexAll (s : String) : JsProof.Result Tokens :=
  if plain s then SmScanner.lex scheme s else JsProof.reject "functionNameMethod" "escape"

theorem lexed {s ts} (spelling : plain s = true) (ok : SmScanner.lex scheme s = .ok ts) :
    lexAll s = .ok ts := by rw [lexAll,ite_eq_left spelling,ok]

def leadSlot : Lexeme := .word "#lead"
def formalSlot : Lexeme := .word "#formal"
def sepSlot : Lexeme := .word "#separator"
def headerSlot : Lexeme := .word "#header"

def methodPart (line : Bool) (c : Char) (cs : Input) :
    Option (JsProof.Test262.Runtime.Lex.Part × Input) :=
  match c,cs with
  | '$','{'::'p'::'r'::'e'::'f'::'i'::'x'::'}'::next::rest =>
    if next = ' ' ∨ next = '\t' then some (.symbol leadSlot,rest) else none
  | '$','{'::'p'::'a'::'r'::'a'::'m'::'}'::rest => some (.symbol formalSlot,rest)
  | '$','{'::'s'::'e'::'p'::'}'::rest => some (.symbol sepSlot,rest)
  | '$','{'::'c'::'l'::'a'::'s'::'s'::'P'::'r'::'e'::'f'::'i'::'x'::'}'::rest =>
    some (.symbol headerSlot,rest)
  | '$',_ => none
  | _,_ => FunctionNameProperty.piece line c cs

def scan (s : Text) :=
  Numeral.Scanner.Stream.scan methodPart (s.length+1) false (s.map Char.ofNat)

def each : List Name → Tokens → Option Unit
  | [],t => do
    let [] ← take [.rc,.rp] t | none
    return ()
  | k::ks,t => do
    let t ← tight (← take [leadSlot] t)
    let t ← take k.definition t
    each ks (← take [.lp,formalSlot,.rp,.lc,.rc,sepSlot] t)

def template (s : Text) : Option Unit := do
  guard (s.length ≤ 2048)
  each methods (← take [.lp,headerSlot,.lc] (← scan s))

end JsProof.Test262.FunctionNameMethod

import Test262CommentUnitsLoops
import Test262NumeralLex
import Test262AsyncFromSyncSyntax

/-!
Complete Script grammar for nested hexadecimal counters and an inclusive numeric counter. The reader validates all four index names, the labels, try/catch checks, source concatenation and both restricted line boundaries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CommentUnits
open JsProof.Values (Text Number)
open JsProof.Objects
open GeneratorMeta (ascii key num str)
open NumericSpaces (Steps)
open UriCodec (hex hex_iff)
open LiteralSpace (isLine line_iff)
open Objects.Assign (bind_some_iff)

open JsProof.Test262.Runtime (Tokens Lexeme Input)
open AsyncFromSync (take textToken numberToken tight start)

def part (line : Bool) (c : Char) (cs : Input) : Option (Runtime.Lex.Part × Input) :=
  match c,cs with
  | '<','='::t => some (.symbol (.word "op:<="),t)
  | '<','<'::_ | '|','|'::'='::_ => none
  | '<',t => some (.symbol (.word "op:<"),t)
  | '|','|'::t => some (.symbol (.word "op:||"),t)
  | _,_ => WhiteLex.part line c cs

def lex (s : String) : JsProof.Result Tokens :=
  match Numeral.Scanner.Stream.scan part (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => JsProof.reject "comment-units" "unsupported counted comment token"

theorem scanned (tokens : lex s = .ok ts) :
    Numeral.Scanner.Stream.Scanned part false (bytes s) ts := by
  rw [lex] at tokens
  split at tokens
  next ok => cases tokens; exact Numeral.Scanner.Stream.sound ok
  next => cases tokens

abbrev Reader (A : Type) := Tokens → Option (A × Tokens)

def tableRead : Nat → Reader Text
  | 0,t => do pure ([],← take [.rb,.semi] t)
  | n+1,t => do
    let ([u],t) ← textToken t | none
    let t ← if n = 0 then some t else take [.comma] t
    let (us,t) ← tableRead n t
    pure (u::us,t)

def loop (name : String) (test : Lexeme) : Reader Nat := fun ts => do
  let t ← take [.word "for",.lp,.word "var",.word name,.eq,.number 0,.semi,.word name,test] ts
  let (bound,t) ← numberToken t
  let t ← tight (← take [.semi,.word name] t)
  return (bound,← take [.increment,.rp,.lc] t)

def label : Reader Text := fun ts => do
  let (s,t) ← textToken (← take [.lp,.word "uu",.same] ts)
  return (s,← take [.rp] t)

def classification : Reader (List Text) := fun ts => do
  let ors := [Lexeme.word "op:||"]
  let (a,t) ← label (← take [.word "var",.word "LineTerminators",.eq,.lp] ts)
  let (b,t) ← label (← take ors t)
  let (c,t) ← label (← take ors t)
  let (d,t) ← label (← take ors t)
  return ([a,b,c,d],← take [.rp,.semi] t)

def failure (args : List Lexeme) (suffix : Text) (ts : Tokens) : Option Tokens := do
  let t ← start "throw" ts
  let t ← take [.word "new",.word "Test262Error",.lp,.str [35],.plus] t
  take [.plus,.str suffix,.rp,.semi,.rc] (← take args t)

def failLine := failure [.word "uu"] [32]
def failBlock := failure [.word "decimalToHexString",.lp,.word "indexI",.rp]

def guarded (minus : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "if",.lp,.word "yy",WhiteLex.different] ts
  let t ← if minus then take [.minus,.number 1] t else take [.number 0] t
  failLine (← take [.rp,.lc] t)

def catchStart := take [.rc,.word "catch",.lp,.word "e",.rp,.lc]

def index (name : String) : List Lexeme := [.word "hex",.lb,.word name,.rb]

def fromChar : List Lexeme := [.word "String",.dot,.word "fromCharCode",.lp]

def nestedLoops (ts : Tokens) : Option Program := do
  let (abc,t) ← tableRead 16 (← take [.word "var",.word "hex",.eq,.lb] ts)
  let lt := Lexeme.word "op:<"
  let (limit,t) ← loop "i1" lt t
  let (n,t) ← loop "i2" lt t
  let (m,t) ← loop "i3" lt t
  let (k,t) ← loop "i4" lt t
  guard (n = limit ∧ m = limit ∧ k = limit)
  let t ← take [.word "try",.lc,.word "var",.word "uu",.eq] t
  let t ← take (index "i1" ++ [.plus] ++ index "i2" ++ [.plus] ++ index "i3" ++ [.plus] ++ index "i4") t
  let t ← take [.semi,.word "var",.word "xx",.eq] t
  let t ← take [.str (ascii "0x"),.plus,.word "uu",.rp,.semi] (← take fromChar t)
  let (ls,t) ← classification t
  let t ← take [.word "var",.word "yy",.eq,.number 0,.semi,.word "eval",.lp,
    .str (ascii "//var "),.plus,.word "xx",.plus,.str (ascii "yy = -1"),.rp,.semi] t
  let t ← take [.word "if",.lp,.word "LineTerminators",WhiteLex.different,.word "true",.rp,.lc] t
  let t ← guarded false t
  let t ← guarded true (← take [.rc,.word "else",.lc] t)
  let t ← failLine (← catchStart (← take [.rc] t))
  let [] ← take [.rc,.rc,.rc,.rc] t | none
  return .line limit abc ls

def oneLoop (ts : Tokens) : Option Program := do
  let (last,t) ← loop "indexI" (.word "op:<=") ts
  let t ← take [.word "try",.lc,.word "var",.word "xx",.eq,.number 0,.semi,
    .word "eval",.lp,.str (ascii "/*var "),.plus] t
  let t ← take [.word "indexI",.rp,.plus,.str (ascii "xx = 1*/"),.rp,.semi] (← take fromChar t)
  let t ← take [.word "var",.word "differs",.eq,.word "xx",WhiteLex.different,.number 0,.semi] t
  let t ← failBlock (ascii " throws") (← catchStart t)
  let t ← failBlock (ascii " differs") (← take [.word "if",.lp,.word "differs",.rp,.lc] t)
  let [] ← take [.rc] t | none
  return .block last

def parse (ts : Tokens) := nestedLoops ts <|> oneLoop ts


def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated strict ok⟩

theorem Pass.replay (ok : Pass strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    Numeral.Scanner.Stream.Scanned part false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,scanned scan,parsed,run.1⟩

end JsProof.Test262.CommentUnits

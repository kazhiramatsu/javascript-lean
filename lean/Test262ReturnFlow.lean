import Test262ReturnFlowLines
import Test262ClassicForLabelRead

/-!
Cover explicit and ASI bare returns, same-line returned values, a skipped compound assignment and an early loop return. Multiplication assignment is one contiguous token. Lines are marked by the actual byte-level scanner.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReturnFlow
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Test262.Runtime.Lex (Part)
open ForOf (smallNumber)
open AsyncFromSync (take tight textToken numberToken)
open ForInGuard (ne testError)

def timesAssign := Lexeme.word "*="

def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '*','='::tail => some (.symbol timesAssign,tail)
  | c,cs => ClassicForLabel.piece line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c::cs => do
    let (part,tail) ← piece line c cs
    let rest ← scan fuel part.after tail
    pure (part.emit line rest)

def lex (source : String) : JsProof.Result Tokens :=
  let cs := bytes source
  match scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "returnFlow" "unsupported return statement token"

theorem line_breaks (b : Bool) (cs : List Char) :
    piece b '\n' cs = some (.space true,cs) ∧ piece b '\r' cs = some (.space true,cs) ∧
    piece b (Char.ofNat 226) (Char.ofNat 128 :: Char.ofNat 168 :: cs) = some (.space true,cs) ∧
    piece b (Char.ofNat 226) (Char.ofNat 128 :: Char.ofNat 169 :: cs) = some (.space true,cs) := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

def line (ts : Tokens) : Option (Line × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "function",.lp,.rp,.lc,.word "return"] ts
  let tok :: _ := ts | none
  let (n,ts) ← smallNumber ts
  let ts ← take [.semi,.rc,.lp,.rp,.comma] ts
  let (wanted,ts) ← Completions.literal ts
  let (msg,ts) ← textToken (← take [.comma] ts)
  pure (⟨tok.line,n,wanted,msg⟩,← take [.rp,.semi] ts)

def more : Nat → Tokens → Option (List Line)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (x,ts) ← line ts
    pure (x :: (← more fuel ts))

def simple (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "__evaluated",.semi,.word "__evaluated",.eq,.lp,
    .word "function",.lp,.rp,.lc,.word "return",.semi,.rc,.rp,.lp,.rp,.semi,
    .word "if",.lp,.word "__evaluated",ne] ts
  let (v,ts) ← Completions.literal ts
  let ts ← testError [] (← take [.rp,.lc] ts)
  let [] ← take [.rc] ts | none
  pure (.bare v)

def current (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← tight (← take [.word "return"] ts)
  take [.word name,.semi] ts

def declaration (name fn : String) (form : Form) (ts : Tokens) : Option (Spec × Tokens) := do
  let (initial,ts) ← smallNumber (← take [.word "var",.word name,.eq] ts)
  let ts ← tight (← take [.semi,.word "function",.word fn,.lp,.rp,.lc,.word name] ts)
  let ts ← take [.increment,.semi] ts
  let ts ← match form with
    | .bare => take [.word "return",.semi] ts
    | .current => current name ts
    | .twice => do current name (← take [.word "return",.semi] ts)
  let (measure,ts) ← smallNumber (← take [.word name,timesAssign] ts)
  pure (⟨initial,measure⟩,← take [.semi,.rc] ts)

def counterCase (name fn : String) (form : Form) (ts : Tokens) : Option (Spec × Nat × Tokens) := do
  let (spec,ts) ← declaration name fn form ts
  let (n,ts) ← smallNumber (← take [.word fn,.lp,.rp,.semi,.word "if",.lp,.word name,ne] ts)
  pure (spec,n,← testError [.plus,.word name] (← take [.rp] ts))

def triple (ts : Tokens) : Option Program := do
  let (a,x,ts) ← counterCase "x1" "myfunc1" .bare ts
  let (b,y,ts) ← counterCase "x2" "myfunc2" .current ts
  let (c,ts) ← declaration "x3" "myfunc3" .twice ts
  let ts ← take [.word "if",.lp,.word "myfunc3",.lp,.rp,ne,.word "undefined",.rp] ts
  let [] ← testError [.plus,.word "myfunc3",.lp,.rp] ts | none
  pure (.counters ⟨a,x,b,y,c⟩)

def total (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "sum",.eq,.number 0,.semi,.lp,.word "function",
    .word "innerTest",.lp,.rp,.lc,.word "for",.lp,.word "var",.word "i",
    .eq,.number 1,.semi,.word "i",.word "<="] ts
  let (limit,ts) ← numberToken ts
  let ts ← tight (← take [.semi,.word "i"] ts)
  let (m+1,ts) ← numberToken (← take [.increment,.rp,.lc,.word "if",.lp,.word "i",.same] ts) | none
  let ts ← take [.rp,.lc,.word "return",.semi,.rc,.word "sum",.addEq,.word "i",.semi,.rc,
    .rc,.rp,.lp,.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,.word "sum",.comma] ts
  let (want,ts) ← numberToken ts
  let (msg,ts) ← textToken (← take [.comma] ts)
  let [] ← take [.rp,.semi] ts | none
  pure (.sum ⟨limit,m,want,msg⟩)

def parse (ts : Tokens) : Option Program := do
  if (take [.word "assert"] ts).isSome then
    let (a,ts) ← line ts
    pure (.lines a (← more 7 ts))
  else simple ts <|> triple ts <|> total ts

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,lexed,parsed,result⟩ := ok
  exact ⟨ts,p,lexed,parsed,check_iff.mpr result⟩

end JsProof.Test262.ReturnFlow

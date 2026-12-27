import Test262DynamicImportRead

/-!
Complete Script and Module lexical goals, including the two template
arguments. Require a line terminator or explicit semicolon after the export,
reject a line terminator before the arrow, and consume both sources to EOF.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicClock
open JsProof.Test262.Runtime (Input Lexeme Tokens)
open ModuleAsync.Read (take)
open Objects.Assign (bind_some_iff)
open Values (Text)

-- A template is accepted only with these exact pure interpolations.
-- A string or identifier cannot generate these punctuation tokens.
def lowerMessage : String := "`${String(imported.time)} > 100`"
def upperMessage : String := "`${String(imported.time)} > ${String(endTime)}`"

def piece (scriptMode line : Bool) (c : Char) (cs : Input) :
    Option (Runtime.Lex.Part × Input) :=
  match c,cs with
  | '`',_ => do
    if let some more := Negative.Header.takeText lowerMessage (c::cs) then
      return (.symbol (.word "<lower>"),more)
    let more ← Negative.Header.takeText upperMessage (c::cs)
    return (.symbol (.word "<upper>"),more)
  | '>',('>' :: _) | '>',('=' :: _) => none
  | '>',_ => some (.symbol (.word ">"),cs)
  | '<','=' :: t => some (.symbol (.word "<="),t)
  | _,_ => Runtime.Lex.read scriptMode line c cs

def scan (scriptMode : Bool) : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c :: cs => do
    let (p,more) ← piece scriptMode line c cs
    let rest ← scan scriptMode fuel p.after more
    pure (p.emit line rest)

inductive Scanned (scriptMode : Bool) : Bool → Input → Tokens → Prop where
  | done : Scanned scriptMode line [] []
  | step {p : Runtime.Lex.Part} : piece scriptMode line c cs = some (p,more) →
    Scanned scriptMode p.after more ts → Scanned scriptMode line (c::cs) (p.emit line ts)

theorem scanned {scriptMode fuel line cs ts} (ok : scan scriptMode fuel line cs = some ts) : Scanned scriptMode line cs ts := by
  induction fuel generalizing line cs ts with
  | zero => cases ok
  | succ n ih =>
    cases cs with
    | nil => cases ok; exact .done
    | cons c cs =>
      rw [scan] at ok
      obtain ⟨⟨p,tail⟩,part,ok⟩ := bind_some_iff.mp ok
      obtain ⟨rest,more,ok⟩ := bind_some_iff.mp ok
      cases ok
      exact .step part (ih more)

def originTokens : List Lexeme :=
  [.word "var",.word "startTime",.eq,.word "Date",.dot,.word "now",.lp,.rp,.semi]

def elapsedTokens : List Lexeme :=
  [.word "endTime",.eq,.word "Date",.dot,.word "now",.lp,.rp,.minus,.word "startTime",.semi]

def handlerTokens : List Lexeme :=
  [.lc,.word "var"] ++ elapsedTokens ++
  [.word "assert",.lp,.word "imported",.dot,.word "time",.word ">",.number 100,
   .comma,.word "<lower>",.rp,.semi,
   .word "assert",.lp,.word "imported",.dot,.word "time",.word "<=",.word "endTime",
   .comma,.word "<upper>",.rp,.semi,.rc,.rp,
   .dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi]

def sourceTokens (ts : Tokens) : Option Text := do
  let ⟨.str path,_⟩ :: t ← take (originTokens ++ [.word "import",.lp]) ts | none
  let t ← take [.rp,.dot,.word "then",.lp,.word "imported"] t
  let t ← DynamicSyntax.Read.arrow t
  let [] ← take handlerTokens t | none
  return path

def loopTokens : List Lexeme :=
  [.word "while",.lp,.word "true",.rp,.lc] ++ elapsedTokens ++
  [.word "if",.lp,.word "endTime",.word ">",.number 100,.rp,
   .lc,.word "break",.semi,.rc,.rc]

def terminate : Tokens → Option Tokens
  | ⟨.semi,_⟩ :: ts => some ts
  | t :: ts => if t.line then some (t::ts) else none
  | [] => none

def moduleTokens (ts : Tokens) : Option Unit := do
  let t ← take (originTokens ++ [.word "var",.word "endTime",.semi,
    .word "export",.lc,.word "endTime",.word "as",.word "time",.rc]) ts
  let t ← terminate t
  let [] ← take loopTokens t | none
  pure ()

def script (strict : Bool) (source : String) : Option Text := do
  let cs ← Runtime.input strict source
  sourceTokens (← scan true (cs.length+1) true cs)

def dependency (source : String) : Option Unit := do
  let cs := bytes source
  moduleTokens (← scan false (cs.length+1) true cs)

structure Parsed (strict : Bool) (source dep : String) (path : Text) : Prop where
  outer : script strict source = some path
  inner : dependency dep = some ()
  caller : ∃ ts, Scanned true true (bytes source) ts ∧ sourceTokens ts = some path
  loaded : ∃ ts, Scanned false true (bytes dep) ts ∧ moduleTokens ts = some ()

theorem parsed {source dep path} (main : script false source = some path)
    (mod : dependency dep = some ()) (strict : Bool) : Parsed strict source dep path := by
  have allModes : script strict source = some path := by
    unfold script at main ⊢
    rw [Runtime.input_eq] at main ⊢
    exact main
  refine ⟨allModes,mod,?_,?_⟩
  · unfold script at main
    rw [Runtime.input_eq] at main
    obtain ⟨ts,part,items⟩ := bind_some_iff.mp (show
      (scan true ((bytes source).length+1) true (bytes source) >>= sourceTokens) = _ from main)
    exact ⟨ts,scanned part,items⟩
  · unfold dependency at mod
    obtain ⟨ts,part,items⟩ := bind_some_iff.mp mod
    exact ⟨ts,scanned part,items⟩

end JsProof.Test262.DynamicClock

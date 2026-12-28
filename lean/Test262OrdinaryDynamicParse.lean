import Test262OrdinaryDynamicInner

/-!
The outer Script consumes the callback itself, the SyntaxError constructor, every statement and each diagnostic. Retain a source witness through the independent scan of each string argument. The mode is authenticated by the outer form.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OrdinaryDynamic
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight textToken numberToken)
open FunctionNew.Read (Reader L dot guardEnd rejectIf failure lit)
open GeneratorMeta (ascii unpack repack)
open AnnexConflict (textArgument Decoded)
open FunctionAccess (Mode)
open ForInGuard (ne)
open Values (Text)

abbrev lex := ForInGuard.lex

inductive Literal where
  | body (site : Site) (text : Text)
  | nested (site : Site) (text : Text)
  | binding (text : Text)
  | identity (aliasing : Bool) (text want : Text)

def Literal.decode : Literal → Option Program
  | .body s arg => fromBody s arg
  | .nested s t => Read.innerBuild s t
  | .binding t => Read.evalExpression t
  | .identity a t w => Read.readIdentity t a w

inductive Recovered : Literal → Program → Prop
  | body (s t d n) (parsed : LexicalDynamic.Parsed t (assignment d n)) :
      Recovered (.body s t) (.build s d n)
  | nested (s t arg d n)
      (directive : LexicalDynamic.exactDirective t = s.caller false)
      (outer : Decoded (Read.nestedBuild s (s.caller false)) [t] arg)
      (inner : LexicalDynamic.Parsed arg (assignment d n)) :
      Recovered (.nested s t) (.build s d n)
  | binding (t)
      (outer : Decoded (Read.expression (LexicalDynamic.exactDirective t)) [t] ()) :
      Recovered (.binding t) (.arguments (LexicalDynamic.exactDirective t))
  | identity (a t want) (outer : Decoded (Read.identity a) [t] ()) :
      Recovered (.identity a t want) (.unicode a want)

theorem recovered {l : Literal} {p} (ok : l.decode = some p) : Recovered l p := by
  cases l with
  | body s t =>
    obtain ⟨d,n,rfl,parsed,_⟩ := complete ok
    exact .body s t d n parsed
  | nested s t =>
    obtain ⟨caller,arg,d,n,outer,rfl,inner,_⟩ := Read.nestedComplete ok
    exact .nested s t arg d n caller outer inner
  | binding t =>
    obtain ⟨rfl,outer⟩ := Read.expressionComplete ok
    exact .binding t outer
  | identity a t w =>
    obtain ⟨rfl,outer⟩ := Read.identityComplete ok
    exact .identity a t w outer

namespace Read

def thrown := take [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",
  .comma,.word "function",.lp,.rp,.lc]

def endThrown := take [.rc,.rp,.semi]

def callEval : Reader Text := fun ts => do
  let (t,ts) ← textToken (← take [.word "eval",.lp] ts)
  pure (t,← take [.rp,.semi] ts)

def constructor (s : Site) : Reader Literal := fun ts => do
  let ts ← if s.expectsSyntax then thrown ts else pure ts
  let nested := match s with
    | .caughtEval | .strictEval => true
    | _ => false
  let (t,ts) ← if nested then callEval ts else build s ts
  let ts ← if s.expectsSyntax then endThrown ts else pure ts
  pure (if nested then .nested s t else .body s t,ts)

def badName : Reader Literal := fun ts => do
  let ts ← take [.word "var",.word "_13_1_41_s",.eq,.lc,.rc,.semi] ts
  let (t,ts) ← callEval (← thrown ts)
  pure (.binding t,← endThrown ts)

def unicode (aliasing : Bool) : Reader Literal := fun ts => do
  let ts ← if aliasing then take [.word "var",.word "funcA",.eq] ts else pure ts
  let (t,ts) ← callEval ts
  let name := if aliasing then "funcA" else "__funcA"
  let (want,ts) ← textToken (← take [.word "if",.lp,.word "typeof",.word name,ne] ts)
  pure (.identity aliasing t want,← guardEnd [] ts)

end Read

/-- A standalone direct eval can be a prefix of a longer Script with
a typeof probe. Only choose an alternative after it consumes the Script. -/
def finished : Option (Literal × Tokens) → Option (Literal × Tokens)
  | some (lit,[]) => some (lit,[])
  | _ => none

theorem finished_iff {r l} : finished r = some (l,[]) ↔ r = some (l,[]) := by
  cases r with
  | none => rfl
  | some pair =>
    obtain ⟨p,tail⟩ := pair
    cases tail with
    | nil => rfl
    | cons => constructor <;> intro bad <;> cases bad

def grammar (ts : Tokens) :=
  finished (Read.constructor .topCall ts) <|> finished (Read.constructor .topDeclaration ts) <|>
  finished (Read.constructor .strictEval ts) <|> finished (Read.constructor .caught ts) <|>
  finished (Read.constructor .caughtEval ts) <|> finished (Read.badName ts) <|>
  finished (Read.unicode false ts) <|> finished (Read.unicode true ts)

def read (m : Mode) (ts : Tokens) : Option Program := do
  let (l,[]) ← grammar ts | none
  let p ← l.decode
  guard (sameMode p.mode m)
  pure p

theorem read_iff {m ts p} :
    read m ts = some p ↔ ∃ l, grammar ts = some (l,[]) ∧ l.decode = some p ∧ p.mode = m := by
  constructor
  · intro ok
    obtain ⟨⟨l,rest⟩,outer,ok⟩ := unpack ok
    cases rest with
    | cons => cases ok
    | nil =>
      obtain ⟨q,inner,ok⟩ := unpack ok
      obtain ⟨_,mode,ok⟩ := unpack ok
      cases ok
      exact ⟨l,outer,inner,sameMode_iff.mp (ScopeEval.allowed mode)⟩
  · rintro ⟨l,outer,inner,rfl⟩
    refine repack outer (repack inner ?_)
    have ok := sameMode_iff.mpr (rfl : p.mode = p.mode)
    rw [ok]
    rfl

end JsProof.Test262.OrdinaryDynamic

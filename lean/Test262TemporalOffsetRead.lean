import Test262TemporalText

/-!
A mixed example file first checks normal results, then RangeError
assertions, in separate for-of statements. A constructor can precede
both loops or be declared between the second array and its use. Only
the loop's own binding may be used in a diagnostic template.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalOffset
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Ready Live)

open Values (Text)
open TemporalLex (take string Reader)
open TemporalInvalid (Attempt)
open TemporalInvalid.Read (beginAssert endAssert)
open TemporalText (Action Expect)

abbrev Tokens := TemporalLex.Tokens

structure Program where
  binding : Option Fixture
  normal : List Text
  action : Action
  expected : Expect
  exceptional : List Text
  late : Option Fixture
  attempts : List Attempt
  deriving Repr, Lean.ToExpr

def label (cs : List Char) : Option (Nat × List Char) := do
  let (level,rest) ← TemporalInvalid.diagnostic 0 cs
  guard (level ≤ 1)
  return (4,rest)

def lexAll (s : String) : Result Tokens :=
  match TemporalInvalid.scanWith label (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported offset example token"

namespace Read

def strings : Nat → Reader (List Text)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb,.semi] ts then return ([],t)
    let (x,t) ← string ts
    if let some t := take [.rb,.semi] t then return ([x],t)
    let (xs,t) ← strings n (← take [.comma] t)
    return (x::xs,t)

def array (name : String) (ts : Tokens) : Option (List Text × Tokens) := do
  strings 65 (← take [.word "const",.word name,.eq,.lb] ts)

def loop (name : String) :=
  take [.word "for",.lp,.word "const",.word "arg",.word "of",.word name,.rp,.lc]

def attempt (s : Site) (b : Option Fixture) (ts : Tokens) : Option (Attempt × Tokens) := do
  let (block,t) ← beginAssert ts
  let (call,a,t) ← TemporalInvalid.Read.site b t
  guard (call.family = s.family ∧ call.op = s.op)
  return (a,← endAssert block 4 t)

def attempts (s : Site) (b : Option Fixture) (ts : Tokens) :
    Option (List Attempt × Tokens) := do
  let (a,t) ← attempt s b ts
  if let .compare _ _ := a then
    let (c,t) ← attempt s b t
    return ([a,c],t)
  return ([a],t)

end Read

def parse (ts : Tokens) : Option Program := do
  let first := TemporalText.Read.fixture ts
  let b := first.map Prod.fst
  let (normal,t) ← Read.array "validStrings" ((first.map Prod.snd).getD ts)
  let (action,t) ← TemporalText.Read.call b none (← Read.loop "validStrings" t)
  let (expected,t) ← TemporalText.Read.helper t <|> TemporalText.Read.same false t
  let (invalid,t) ← Read.array "invalidStrings" (← take [.rc] t)
  let second := TemporalText.Read.fixture t
  let late := second.map Prod.fst
  guard (b.isNone || late.isNone)
  let t ← Read.loop "invalidStrings" ((second.map Prod.snd).getD t)
  let (calls,t) ← Read.attempts action.site (b <|> late) t
  let [] ← take [.rc] t | none
  return ⟨b,normal,action,expected,invalid,late,calls⟩

def input (x : Text) : TemporalText.Example := ⟨x,none,[]⟩

def Program.good (p : Program) : TemporalText.Program :=
  ⟨p.binding,true,false,p.normal.map input,p.action,p.expected,none⟩

def Program.bound (p : Program) : Option Fixture := p.binding <|> p.late

def check (helpers : Bool) (p : Program) : Bool :=
  TemporalText.check helpers p.good && (p.binding.isNone || p.late.isNone) &&
    TemporalInvalid.prepared p.action.site p.bound &&
    decide (p.exceptional.length ≤ Arrays.maxLength) && !p.exceptional.isEmpty &&
    !p.attempts.isEmpty &&
    p.attempts.all (Attempt.admitted p.action.site p.bound) &&
    p.exceptional.all (TemporalInvalid.fails p.action.site)

end JsProof.Test262.TemporalOffset

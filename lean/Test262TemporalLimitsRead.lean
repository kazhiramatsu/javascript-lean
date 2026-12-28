import Test262TemporalOffset
import ObjectTemporalRangeResult

/-!
Parse the discarded results as real calls. The two comparison
orders are independent, as are the calls in the two loops. A diagnostic
may substitute only the iteration variable.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalLimits
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Ready Live)

open TemporalInvalid (Attempt)
open TemporalLex (take)
open Values (Text)
open ISO.Bounds (Stamp Policy Verdict)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

structure Program where
  site : Site
  binding : Option Fixture
  valid : List Text
  calls : List Attempt
  invalid : List Text
  assertions : List Attempt
  deriving Repr, Lean.ToExpr

namespace Read
open TemporalInvalid.Read (site beginAssert endAssert)

def same (a b : Site) : Bool := decide (a.family = b.family ∧ a.op = b.op)

def action (b : Option Fixture) (mustThrow : Bool) (ts : Tokens) :
    Option (Site × Attempt × Tokens) := do
  if mustThrow then
    let (block,t) ← beginAssert ts
    let (s,a,t) ← site b t
    return (s,a,← endAssert block 1 t)
  let (s,a,t) ← site b ts
  return (s,a,← take [.semi] t)

def body (b : Option Fixture) (mustThrow : Bool) (ts : Tokens) :
    Option (Site × List Attempt × Tokens) := do
  let (s,a,t) ← action b mustThrow ts
  if let .compare _ _ := a then
    let (other,x,t) ← action b mustThrow t
    guard (same s other)
    return (s,[a,x],← take [.rc] t)
  return (s,[a],← take [.rc] t)

end Read

def parse (ts : Tokens) : Option Program := do
  let decl := TemporalInvalid.Read.fixture ts
  let b := decl.map Prod.fst
  let (good,t) ← TemporalOffset.Read.array "validStrings" ((decl.map Prod.snd).getD ts)
  let (s,xs,t) ← Read.body b false (← TemporalOffset.Read.loop "validStrings" t)
  let (bad,t) ← TemporalOffset.Read.array "invalidStrings" t
  let (other,ys,[]) ← Read.body b true (← TemporalOffset.Read.loop "invalidStrings" t) | none
  guard (Read.same s other)
  return ⟨s,b,good,xs,bad,ys⟩

def policy : Attempt → Option Policy
  | .offset m => Policy.read m
  | _ => some .reject

/-- A named comparison operand and the member receiver are precisely
    the original object in the shared binding. -/
def allowed (s : Site) (b : Option Fixture) (a : Attempt) : Bool :=
  a.admitted s b && match a with
  | .direct | .offset _ => b.isNone
  | .compare _ .bound => true
  | .receiver => [.equals,.since,.until].contains s.op
  | _ => false

def apply (s : Site) (b : Option Payload) (v : Stamp) (a : Attempt) : Option Verdict :=
  match a,b with
  | .direct,none | .offset _,none => some (.normal .instanceValue)
  | .compare true .bound,some other => ISO.Bounds.compare v.payload other
  | .compare false .bound,some other => ISO.Bounds.compare other v.payload
  | .receiver,some other =>
    match s.op with
    | .equals => ISO.Bounds.same v other
    | .since => ISO.Bounds.difference v.payload other
    | .until => ISO.Bounds.difference other v.payload
    | _ => none
  | _,_ => none

def actual (b : Option Fixture) : Option Payload := b.bind (fun x => x.input.evaluate)

def expect (s : Site) (b : Option Fixture) (x : Text) (success : Bool) (a : Attempt) : Bool :=
  if allowed s b a then
    match policy a with
    | none => false
    | some m =>
      match ISO.Bounds.read s.family x m with
      | none => false
      | some v =>
        match v.reason with
        | some _ => !success
        | none =>
          match apply s (actual b) v a with
          | some answer => answer.valid && decide (answer.success = success)
          | none => false
  else false

def group (s : Site) (b : Option Fixture) (xs : List Text) (ok : Bool) (calls : List Attempt) :=
  decide (xs.length ≤ Arrays.maxLength) && !xs.isEmpty && !calls.isEmpty &&
    xs.all (fun x => calls.all (expect s b x ok))

def check (p : Program) : Bool :=
  p.site.target.admitted && p.site.goal.isSome && decide (p.site.goal = ISO.target p.site.family) &&
  TemporalInvalid.prepared p.site p.binding &&
  group p.site p.binding p.valid true p.calls &&
  group p.site p.binding p.invalid false p.assertions

end JsProof.Test262.TemporalLimits

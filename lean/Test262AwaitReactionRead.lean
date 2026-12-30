import Test262AwaitReactionBody
import Test262AsyncFromSyncSyntax

/-!
Script forms with the pinned asyncTest wrapper. The scanner delegates to Runtime except for logical OR. Enforce no LineTerminator after async or throw and before postfix ++. The only ASI boundaries are followed by a word starting a new statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AwaitReaction
open JsProof.Test262.Runtime (Lexeme Tokens Input)
open AsyncFromSync (take textToken tight finish)

def extra (line : Bool) : Char → Input → Option (Runtime.Lex.Part × Input)
  | '|','|'::'='::_ => none
  | '|','|'::cs => some (.symbol (.word "||"),cs)
  | c,cs => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _, _, [] => some []
  | 0, _, _ => none
  | fuel+1, line, c :: cs => do
    let (part, more) ← extra line c cs
    let tail ← scan fuel part.after more
    return part.emit line tail

def lex (body : String) : Result Tokens :=
  let chars := bytes body
  match scan (chars.length+1) false chars with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported await expression token"

inductive Scanned : Bool → List Char → Tokens → Prop where
  | done : Scanned line [] []
  | cons : extra line c cs = some (p,more) →
      Scanned p.after more ts → Scanned line (c :: cs) (p.emit line ts)

theorem scan_sound {fuel line body ts} (h : scan fuel line body = some ts) :
    Scanned line body ts := by
  induction fuel generalizing line body ts with
  | zero =>
    cases body with
    | nil => cases h; exact .done
    | cons => cases h
  | succ fuel ih =>
    cases body with
    | nil => cases h; exact .done
    | cons c cs =>
      cases step : extra line c cs with
      | none => simp [scan, step] at h
      | some pair =>
        obtain ⟨part, more⟩ := pair
        cases next : scan fuel part.after more with
        | none => simp [scan, step, next] at h
        | some rest =>
          simp [scan, step, next] at h
          subst ts
          exact .cons step (ih next)

theorem scanned (ok : lex b = .ok ts) : Scanned false (bytes b) ts := by
  unfold lex at ok
  dsimp only at ok
  cases step : scan ((bytes b).length+1) false (bytes b) with
  | none => rw [step] at ok;cases ok
  | some out => rw [step] at ok;cases ok;exact scan_sound step



def small : Tokens → Option (Nat × Tokens)
  | ⟨.number n,_⟩::ts => do guard (n ≤ 999999); return (n,ts)
  | _ => none

def same := take [.word "assert",.dot,.word "sameValue",.lp]
def endCall := take [.rp,.semi]

def comparison (x : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,ts) ← small (← take [.word x,.comma] (← same ts))
  return (n,← endCall ts)

def enter (ts : Tokens) : Option Tokens := do
  take [.word "function",.word "foo",.lp,.rp,.lc] (← AsyncFromSync.start "async" ts)

def leave (ts : Tokens) : Option Unit := do
  let [] ← take [.rc,.word "asyncTest",.lp,.word "foo",.rp,.semi] ts | none

def object (x : String) :=
  take [.word "var",.word x,.eq,.lc,.rc,.semi]

def method := take [.word "var",.word "thenable",.eq,.lc,.word "then",.colon,
  .word "function",.lp,.word "resolve",.comma,.word "reject",.rp,.lc]

def caught (native : Bool) (ts : Tokens) : Option Unit := do
  let ts ← take [.word "var",.word "caught",.eq,.word "false",.semi,.word "try",.lc,.word "await"] ts
  let input : List Lexeme := if native then
    [.word "Promise",.dot,.word "reject",.lp,.word "err",.rp]
    else [.word "thenable"]
  let ts ← take [.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "caught",
    .eq,.word "true",.semi] (← take input ts)
  let ts ← take [.word "e",.comma,.word (if native then "err" else "error"),.rp,.semi,
    .rc,.word "assert",.lp,.word "caught",.rp,.semi] (← same ts)
  leave ts

def outside (ts : Tokens) : Option Program := do
  if let some t := object "error" ts then
    let t ← tight (← take [.word "throw"] (← method t))
    let t ← finish (← take [.word "error",.semi,.rc,.rc] t)
    caught false (← enter t)
    return .raised
  let (v,t) ← small (← take [.word "resolve",.lp] (← method ts))
  let t ← finish (← take [.rp,.semi,.rc,.rc] t)
  let (k,t) ← small (← take [.word "await",.word "thenable",.comma] (← same (← enter t)))
  leave (← endCall t)
  return .delivered v k

def disjunction (ts : Tokens) : Option Program := do
  let (s,t) ← textToken ts
  let t ← take [.semi,.word "let",.word "shouldNotBeAwaited",.eq,.lc,.word "then",.colon,
    .word "function",.lp,.word "onFulfilled",.rp,.lc,.word "x",.eq] t
  let (poison,t) ← textToken t
  let t ← take [.semi,.word "Promise",.dot,.word "resolve",.lp,.rp,.dot,.word "then",.lp,
    .word "onFulfilled",.rp,.semi,.rc,.rc,.semi] t
  let t ← take [.word "await",.word "false",.word "||",.word "shouldNotBeAwaited",.semi] t
  let (expected,t) ← textToken (← take [.word "x",.comma] (← same t))
  leave (← endCall t)
  return .disjunction s poison expected

def numberExpr (x : Nat) (ts : Tokens) : Option Program := do
  let t ← take [.semi,.word "let",.word "y",.eq,.word "await"] ts
  if let some t := take [.word "x"] t then
    let (a,t) ← comparison "y" (← take [.increment,.semi] (← tight t))
    let (b,t) ← comparison "x" t
    leave t
    return .postfix x a b
  let (y,t) ← small (← take [.word "Promise",.dot,.word "resolve",.lp] t)
  let (z,t) ← comparison "y" (← finish (← take [.rp,.star,.word "x"] t))
  leave t
  return .product x y z

def inside (ts : Tokens) : Option Program := do
  if let some t := object "err" ts then
    caught true t
    return .rejected
  if let some t := take [.word "var",.word "thenable",.eq,.lc,.word "then",.colon] ts then
    let (n,t) ← small t
    let t ← take [.rc,.semi,.word "var",.word "res",.eq,.word "await",.word "thenable",.semi] t
    let t ← take [.word "res",.comma,.word "thenable",.rp,.semi] (← same t)
    leave t
    return .inert n
  let t ← take [.word "let",.word "x",.eq] ts
  if let some (n,tail) := small t then
    return ← numberExpr n tail
  disjunction t

def parse (ts : Tokens) : Option Program :=
  match enter ts with
  | some t => inside t
  | none => outside ts

end JsProof.Test262.AwaitReaction

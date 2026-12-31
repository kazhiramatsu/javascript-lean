import Test262SmTypedReverseRun
import Test262SmTypedIncludesSyntax

/-!
Retain both constructor expressions, fractions, remote dispatch, invalid receivers and the final getter. The closing brace and EOF are mandatory.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedReverse
open Values (Number Datum)
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (numberToken take)
open SmTypedMethods (Reader)
open SmTypedMapped (Arg)

-- The leading dot is part of a decimal only when the complete token has
-- one digit before a delimiter. Longer tokens are left unsupported.
def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '.',d::e::tail =>
    if '0' ≤ d && d ≤ '9' && (e == ',' || e == ']') then
      some (.symbol (.tenths 0 (d.toNat-48)),e::tail)
    else SmTypedMethods.piece line c cs
  | _,_ => SmTypedMethods.piece line c cs
def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

def datum : Reader Datum
  | ⟨.tenths 0 d,_⟩::t => do
    guard (d ≤ 9)
    let x ← Decimal.ofParts false d (-1)
    pure (.number x,t)
  | ts => do
    let (n,t) ← numberToken ts
    guard (n ≤ 4096)
    pure (.number (.ofNat n),t)

theorem fraction (digit : Nat) (ok : Decimal.ofParts false digit (-1) = some x) :
    Decimal.Rounded false digit 10 x := (Decimal.ofParts_iff ..).mp ok |>.2.2

def constructor (ts : Tokens) : Option (Arg × Tokens) := do
  let t ← take [.word "new",.word "constructor",.lp] ts
  if let some t := take [.rp] t then return (.empty,t)
  if let some (n,t) := numberToken t then
    guard (n ≤ 10)
    return (.direct n,← take [.rp] t)
  let (xs,t) ← SmTypedMethods.items datum t
  pure (.list xs,← take [.rp] t)

def assertion := take [.word "assert",.dot,.word "deepEqual",.lp]

def trial (other : Bool) (ts : Tokens) : Option (Trial × Tokens) := do
  let t ← assertion ts
  let t ← if other then take [.word "reverse",.dot,.word "call",.lp] t else some t
  let (before,t) ← constructor t
  let t ← take (if other then [.rp,.comma] else
    [.dot,.word "reverse",.lp,.rp,.comma]) t
  let (after,t) ← constructor t
  pure (⟨before,after⟩,← take [.rp,.semi] t)

def trials : Nat → Reader (List Trial)
  | 0,t => some ([],t)
  | k+1,t => do
    let (x,t) ← trial false t
    let (xs,t) ← trials k t
    pure (x::xs,t)

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "otherGlobal",.eq,.word "$262",.dot,.word "createRealm",
    .lp,.rp,.dot,.word "global",.semi,.word "for",.lp,.word "var",.word "constructor",
    .word "of",.word "anyTypedArrayConstructors",.rp,.lc] ts
  let (n,t) ← numberToken (← take [.word "constructor",.dot,.word "prototype",.dot,
    .word "reverse",.dot,.word "length",.comma] (← assertion t))
  let (calls,t) ← trials 9 (← take [.rp,.semi] t)
  let (other,t) ← trial true (← SmTypedMethods.foreign entry t)
  let t ← SmTypedMethods.rejectedCalls entry "reverse" t
  let (last,t) ← constructor (← take [.word "Object",.dot,.word "defineProperty",.lp] t)
  let (msg,t) ← SmTypedMethods.raising t
  let [] ← take [.dot,.word "reverse",.lp,.rp,.semi,.rc] t | none
  pure ⟨n,calls,other,last,msg⟩

def select (fallback : Trial) : List Trial → Nat → Trial
  | [],_ => fallback
  | x::_,0 => x
  | _::xs,i+1 => select fallback xs i

def atTrial (p : Program) (i : Nat) := select p.across p.calls i

def exactCalls (p : Program) := [atTrial p 0,atTrial p 1,atTrial p 2,atTrial p 3,atTrial p 4,atTrial p 5,atTrial p 6,atTrial p 7,atTrial p 8]

theorem assembled {p : Program} (n : p.arity = entry.arity) (l : p.calls = exactCalls p)
    (x0 : (atTrial p 0).check = true)
    (x1 : (atTrial p 1).check = true)
    (x2 : (atTrial p 2).check = true)
    (x3 : (atTrial p 3).check = true)
    (x4 : (atTrial p 4).check = true)
    (x5 : (atTrial p 5).check = true)
    (x6 : (atTrial p 6).check = true)
    (x7 : (atTrial p 7).check = true)
    (x8 : (atTrial p 8).check = true)
    (other : p.across.check = true)
    (last : SmTypedMapped.allowed p.last = true) : approved p = true := by
  have calls : p.calls.all Trial.check = true := by
    rw [l,exactCalls,List.all_cons,x0,
      List.all_cons,x1,
      List.all_cons,x2,
      List.all_cons,x3,
      List.all_cons,x4,
      List.all_cons,x5,
      List.all_cons,x6,
      List.all_cons,x7,
      List.all_cons,x8]
    rfl
  have count : p.calls.length = 9 := by rw [l]; rfl
  exact checks_iff.mpr ⟨n,count,fun _ hit => checked_iff.mp ((Values.checked_all ..).mp calls _ hit),
    checked_iff.mp other,SmTypedMapped.allowed_iff.mp last⟩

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

end JsProof.Test262.SmTypedReverse

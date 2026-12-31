import Test262SmTypedRelativeRun
import Test262SmTypedIncludes

/-!
Retain the signed Number index, exact input and expected answer of every call. Distinguish negative Infinity, positive Infinity, NaN, zero and empty input from missing syntax.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedRelative
open Values (Datum Number)
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take numberToken)
open SmTypedIncludes (sameValue construct)
open SmTypedMethods (Reader)
abbrev piece := SmTypedMethods.piece
abbrev scheme := SmTypedMethods.scheme
abbrev lex := SmTypedMethods.lex

def index : Reader Number
  | ⟨.word "NaN",_⟩::t => some (.nan,t)
  | ⟨.word "Infinity",_⟩::t => some (.posInfinity,t)
  | ⟨.minus,_⟩::⟨.word "Infinity",_⟩::t => some (.negInfinity,t)
  | t => SmTypedIncludes.offset t

def expect : Reader Datum
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | t => do
    let (n,t) ← numberToken t
    guard (n ≤ 4096)
    pure (.number (.ofNat n),t)

def query (ts : Tokens) : Option (Query × Tokens) := do
  let (n,t) ← index ts
  let (expected,t) ← expect (← take [.rp,.comma] t)
  pure (⟨n,expected⟩,← take [.rp,.semi] t)

def direct (ts : Tokens) : Option (Query × Tokens) := do
  query (← take [.dot,.word "at",.lp] ts)

def literal (ts : Tokens) : Option (List Nat × Tokens) := do
  construct (← sameValue ts)

def rest (ns : List Nat) : Nat → Reader (List Query)
  | 0,t => some ([],t)
  | k+1,t => do
    let (xs,t) ← literal t
    guard (xs = ns)
    let (q,t) ← direct t
    let (qs,t) ← rest ns k t
    pure (q::qs,t)

def block (repeatCount : Nat) (ts : Tokens) : Option (Site × Tokens) := do
  let (ns,t) ← literal ts
  let (q,t) ← direct t
  let (qs,t) ← rest ns repeatCount t
  pure (⟨ns,q::qs⟩,t)

def parse (ts : Tokens) : Option Program := do
  let (n,t) ← SmTypedMethods.metadata entry ts
  let (first,t) ← block 1 t
  let (second,t) ← block 2 t
  let (third,t) ← block 9 t
  let t ← sameValue (← SmTypedMethods.foreign entry t)
  let (ys,t) ← construct (← take [.word "at",.dot,.word "call",.lp] t)
  let (other,t) ← query (← take [.comma] t)
  let t ← SmTypedMethods.rejectedCalls entry "'at'" t
  let (zs,t) ← construct (← take [.word "Object",.dot,.word "defineProperty",.lp] (← sameValue t))
  let (msg,t) ← SmTypedMethods.raising t
  let (last,t) ← direct t
  let [] ← take [.rc] t | none
  pure ⟨n,first,second,third,⟨ys,[other]⟩,⟨zs,[last]⟩,msg⟩

theorem assembled {p : Program} (n : p.arity = entry.arity) (a : p.first.check 2 = true)
    (b : p.second.check 3 = true) (c : p.third.check 10 = true) (d : p.across.check 1 = true)
    (e : p.last.check 1 = true) : approved p = true :=
  checks_iff.mpr ⟨n,site_iff.mp a,site_iff.mp b,site_iff.mp c,site_iff.mp d,site_iff.mp e⟩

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

end JsProof.Test262.SmTypedRelative

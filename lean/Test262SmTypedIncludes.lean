import Test262SmTypedIncludesRun
import Test262SmTypedIncludesSyntax

/-!
The constructor expression repeats on each invocation. Only combine the literal payload after matching the full repetition, keeping every offset, the distinct needle types and each expected Boolean.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedIncludes
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)
open TypedArrayBrands (Entry resolve)
open SmTypedWalk (Input Checked Backed Created checkInput created input_iff)

open SmTypedMethods (Method Header Rejected Trap Ready snapshot ready trapped poison installed)
open SmTypedPoisonBuffer (trap)

open SmTypedMethods (Reader items)
abbrev piece := SmTypedMethods.piece
abbrev scheme := SmTypedMethods.scheme
abbrev lex := SmTypedMethods.lex

def sameValue := take [.word "assert",.dot,.word "sameValue",.lp]

def construct (ts : Tokens) : Option (List Nat × Tokens) := do
  let (xs,t) ← items numberToken (← take [.word "new",.word "constructor",.lp] ts)
  pure (xs,← take [.rp] t)

def offset : Reader Number
  | ⟨.minus,_⟩::⟨.number n,_⟩::t => do
    guard (n ≤ 4096)
    pure (if n = 0 then .negZero else .ofInt (-Int.ofNat n),t)
  | ⟨.number n,_⟩::t => do
    guard (n ≤ 4096)
    pure (.ofNat n,t)
  | _ => none

def argument : Reader Datum
  | ⟨.str s,_⟩::t => some (.text s,t)
  | t => do
    let (n,t) ← offset t
    pure (.number n,t)

def query (ts : Tokens) : Option (Query × Tokens) := do
  let (d,t) ← argument ts
  let (o,t) ← if let some t := take [.comma] t then do
      let (n,t) ← offset t
      pure (some n,t)
    else pure (none,t)
  let (expected,t) ← AsyncFromSync.booleanToken (← take [.rp,.comma] t)
  pure (⟨d,o,expected⟩,← take [.rp,.semi] t)

def invoke := take [.dot,.word entry.key,.lp]

def first (ts : Tokens) : Option (List Nat × Query × Tokens) := do
  let (ns,t) ← construct (← sameValue ts)
  let (q,t) ← query (← invoke t)
  pure (ns,q,t)

def calls (ns : List Nat) : Nat → Reader (List Query)
  | 0,t => some ([],t)
  | k+1,t => do
    let (ns',q,t) ← first t
    guard (ns' = ns)
    let (tail,t) ← calls ns k t
    pure (q::tail,t)

def parse (ts : Tokens) : Option Program := do
  let (arity,t) ← SmTypedMethods.metadata entry ts
  let (xs,q,t) ← first t
  let (qs,t) ← calls xs 9 t
  let t ← sameValue (← SmTypedMethods.foreign entry t)
  let (ys,t) ← construct (← take [.word entry.key,.dot,.word "call",.lp] t)
  guard (ys = xs)
  let (other,t) ← query (← take [.comma] t)
  let t ← SmTypedMethods.rejectedCalls entry "reverse" t
  let (zs,t) ← construct (← take [.word "Object",.dot,.word "defineProperty",.lp] (← sameValue t))
  guard (zs = xs)
  let (msg,t) ← SmTypedMethods.raising t
  let (last,t) ← query (← invoke t)
  let [] ← take [.rc] t | none
  pure ⟨arity,xs,q::qs,other,last,msg⟩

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

end JsProof.Test262.SmTypedIncludes

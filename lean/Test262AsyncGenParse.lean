
import Test262AsyncGenRead

/- Complete script reader. Every continuation and assertion is consumed,
   including both branches of the first then and the final $DONE pair. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncGen
open JsProof.Test262.Runtime (Lexeme)

structure Prelude where
  outer : List String := []
  count : Bool := false
  yields : Option Nat := none
  delegated : Option (List Item) := none

private def names : Nat → Reader (List String)
  | n+1, ⟨.word name,_⟩ :: ⟨.comma,_⟩ :: ts => do
    guard (simple name)
    let (xs,rest) ← names n ts
    return (name :: xs,rest)
  | _+1, ⟨.word name,_⟩ :: ⟨.semi,_⟩ :: ts => do
    guard (simple name)
    return ([name],ts)
  | _, _ => none

private def yields : Nat → Reader Nat
  | n+1, ⟨.word "yield",_⟩ :: ⟨.semi,_⟩ :: ts => do
    let (k,rest) ← yields n ts
    return (k+1,rest)
  | _+1, ⟨.rc,_⟩ :: ts => do
    return (0,← take [.rp,.lp,.rp,.semi] ts)
  | _, _ => none

private def arrayInput (s : Prelude) : Reader (List Item)
  | ⟨.lb,_⟩ :: ⟨.word "iter",_⟩ :: ⟨.rb,_⟩ :: ts => do
    guard s.yields.isSome
    return ([.inner],ts)
  | ts => do
    guard s.yields.isNone
    let (.array xs,tail) ← literal 32 ts | none
    return (xs,tail)

def prelude (s : Prelude) : Nat → Reader Prelude
  | 0, _ => none
  | n+1, ⟨.word kw,_⟩ :: ⟨.word "iterCount",_⟩ :: ⟨.eq,_⟩ :: ⟨.number 0,_⟩ :: ⟨.semi,_⟩ :: ts => do
    guard (!s.count && (kw == "let" || kw == "var"))
    prelude { s with count := true } n ts
  | n+1, ⟨.word "var",_⟩ :: ⟨.word "asyncIter",_⟩ :: ⟨.eq,_⟩ :: ⟨.lp,_⟩ ::
      ⟨.word "async",_⟩ :: ⟨.word "function",false⟩ :: ts => do
    guard s.delegated.isNone
    let ⟨.star,false⟩ :: tail ← take [.star,.lp,.rp,.lc,.word "yield"] ts | none
    let (items,rest) ← arrayInput s tail
    let more ← take [.semi,.rc,.rp,.lp,.rp,.semi] rest
    prelude { s with delegated := some items } n more
  | n+1, ⟨.word "let",_⟩ :: ts => do
    let (xs,rest) ← names (ts.length+1) ts
    let outer := xs ++ s.outer
    guard (distinct outer)
    prelude { s with outer } n rest
  | n+1, ⟨.word "const",_⟩ :: ⟨.word "iter",_⟩ :: ts => do
    guard (s.yields.isNone && s.delegated.isNone)
    let ts ← take [.eq,.lp,.word "function",.star,.lp,.rp,.lc] ts
    let (k,rest) ← yields (ts.length+1) ts
    prelude { s with yields := some k } n rest
  | _+1, ts => some (s,ts)

private def head : Reader (Form × String)
  | ⟨.word "async",_⟩ :: ⟨.word "function",false⟩ :: ts => do
    let (form,tail) := match ts with
      | ⟨.star,_⟩ :: tail => (Form.generator,tail)
      | _ => (.function,ts)
    let ⟨.word name,_⟩ :: rest := tail | none
    guard (name == "fn" || name == "gen")
    return ((form,name),← take [.lp,.rp,.lc,.word "for",.word "await",.lp] rest)
  | _ => none

private def assignment (s : Prelude) (ts : Tokens) : Option (Target × Tokens) := do
  let (declare,ts) := match ts with
    | ⟨.word "var",_⟩ :: tail | ⟨.word "let",_⟩ :: tail
    | ⟨.word "const",_⟩ :: tail => (true,tail)
    | _ => (false,ts)
  let (target,tail) ← pattern 32 ts
  guard (distinct target.names)
  guard (target.names.all (fun k => s.outer.contains k != declare))
  return (target,← take [.word "of"] tail)

private def input (s : Prelude) (ts : Tokens) : Option (List Item × Tokens) := do
  match s.delegated with
  | none => arrayInput s ts
  | some items => return (items,← take [.word "asyncIter"] ts)

private def message : Tokens → Option Tokens
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: ⟨.rp,_⟩ :: ts
  | ⟨.rp,_⟩ :: ts => some ts
  | _ => none

private def assertion (bound : List String) : Reader Assertion
  | ⟨.word "sameValue",_⟩ :: ⟨.lp,_⟩ :: ⟨.word name,_⟩ :: ⟨.comma,_⟩ :: ts => do
    guard (bound.contains name)
    let (v,rest) ← scalar ts
    return (.same name v,← take [.semi] (← message rest))
  | ⟨.word "throws",_⟩ :: ts => do
    let tail ← take [.lp,.word "ReferenceError",.comma,.word "function",.lp,.rp,.lc] ts
    let ⟨.word name,_⟩ :: more := tail | none
    -- No host or harness global with one of these names in the fresh realm.
    guard (["a","b","c","w","x","y","z"].contains name)
    return (.free name,← take [.semi] (← message (← take [.semi,.rc] more)))
  | _ => none

private def counting (bound : List String) : Nat → Reader (List Assertion)
  | n+1, ⟨.word "assert",_⟩ :: ⟨.dot,_⟩ :: ts => do
    let (a,tail) ← assertion bound ts
    let (xs,rest) ← counting bound n tail
    return (a :: xs,rest)
  | _+1, ts => do
    return ([],← take [.word "iterCount",.addEq,.number 1,.semi,.rc,.rc] ts)
  | 0, _ => none

private def body (s : Prelude) (bound : List String) : Reader Body
  | ⟨.word "return",_⟩ :: ⟨.semi,_⟩ :: ⟨.rc,_⟩ :: ⟨.rc,_⟩ :: ts => some (.ret,ts)
  | ts => do
    guard s.count
    let (checks,rest) ← counting bound (ts.length+1) ts
    return (.count checks,rest)

private def call (form : Form) (name : String) (ts : Tokens) : Option Tokens := do
  let (save,tail) := match ts with
    | ⟨.word "let",_⟩ :: ⟨.word "promise",_⟩ :: ⟨.eq,_⟩ :: rest => (true,rest)
    | _ => (false,ts)
  let tail ← take [.word name,.lp,.rp] tail
  let tail ← match form with
    | .function => some tail
    | .generator => take [.dot,.word "next",.lp,.rp] tail
  let tail ← if save then take [.semi,.word "promise"] tail else some tail
  take [.dot,.word "then",.lp] tail

private def same := [Lexeme.word "assert",.dot,.word "sameValue",.lp]

private def rejection (count : Option Values.Text) (ts : Tokens) : Option (Observer × Tokens) := do
  let tail ← take [.comma,.lp,.lc,.word "constructor",.rc,.rp,.arrow,.lc] ts
  let (n,tail) ← match count with
    | none => some (0,tail)
    | some _ => do
      let ⟨.number n,_⟩ :: rest ← take (same ++ [.word "iterCount",.comma]) tail | none
      pure (n,← take [.semi] (← message rest))
  let ⟨.word kind,_⟩ :: tail ← take (same ++ [.word "constructor",.comma]) tail | none
  let e ← match kind with
    | "TypeError" => some Fault.typeError
    | "ReferenceError" => some .referenceError
    | "Test262Error" => some .testError
    | _ => none
  let observer := match count with
    | none => Observer.rejects e
    | some text => .rejectsAfter n e text
  return (observer,← take [.semi,.rc,.rp] (← message tail))

private def observer (s : Prelude) : Reader Observer
  | ⟨.word "_",_⟩ :: ⟨.arrow,_⟩ :: ⟨.lc,_⟩ :: ⟨.word "throw",_⟩ ::
      ⟨.word "new",false⟩ :: ⟨.word "Test262Error",_⟩ :: ⟨.lp,_⟩ :: ⟨.str _,_⟩ :: ts => do
    rejection none (← take [.rp,.semi,.rc] ts)
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.arrow,_⟩ :: ⟨.word "$DONE",_⟩ ::
      ⟨.lp,_⟩ :: ⟨.str text,_⟩ :: ⟨.rp,_⟩ :: ts => do
    guard s.count
    rejection (some text) ts
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.arrow,_⟩ :: ⟨.lc,_⟩ :: ts => do
    guard s.yields.isSome
    let ⟨.word bool,_⟩ :: tail ← take (same ++
      [.word "iter",.dot,.word "next",.lp,.rp,.dot,.word "done",.comma]) ts | none
    guard (bool == "true" || bool == "false")
    return (.closed (bool == "true"),← take [.semi,.rc,.rp] (← message tail))
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.arrow,_⟩ :: ts => do
    guard s.count
    let ⟨.number n,_⟩ :: tail ← take (same ++ [.word "iterCount",.comma]) ts | none
    return (.count n,← take [.comma,.word "$DONE",.rp] (← message tail))
  | _ => none

def parse (ts : Tokens) : Option Program := do
  guard (ts.length ≤ 4294967295)
  let (s,ts) ← prelude {} (ts.length+1) ts
  let ((form,name),ts) ← head ts
  let (target,ts) ← assignment s ts
  let (items,ts) ← input s ts
  let (instructions,ts) ← body s target.names (← take [.rp,.lc] ts)
  let (obs,ts) ← observer s (← call form name ts)
  let [] ← take [.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] ts | none
  return ⟨form,target.pattern,items,instructions,obs,s.yields,s.outer,s.delegated.isSome⟩

end JsProof.Test262.AsyncGen

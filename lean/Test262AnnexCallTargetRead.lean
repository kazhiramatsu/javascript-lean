import Test262AnnexCallTargetWatch
import Test262AsyncFromSyncSyntax

/-! A closed Script grammar. The two callable declarations retain
their exact names and bodies. Restricted return and postfix lines
are checked using the lexer's line flags. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
namespace JsProof.Test262.AnnexCallTarget
open Objects.WebCallTarget
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start)

abbrev lexAll := AsyncFromSync.lexAll
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def hook (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "fCalled",.eq,.word "false",.semi,
    .word "var",.word "fValueOfCalled",.eq,.word "false",.semi,
    .word "function",.word "f",.lp,.rp,.lc,.word "fCalled",.eq,.word "true",.semi] ts
  let u ← take [.lc,.word "valueOf",.lp,.rp,.lc,.word "fValueOfCalled",
    .eq,.word "true",.semi] (← start "return" t)
  take [.number 1,.semi,.rc,.rc,.semi,.rc] (← start "return" u)

def right (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "gCalled",.eq,.word "false",.semi,
    .word "function",.word "g",.lp,.rp,.lc,.word "gCalled",.eq,.word "true",.semi] ts
  take [.number 1,.semi,.rc] (← start "return" t)

def lhs : Callee → List Lexeme
  | .object => [.word "f",.lp,.rp]
  | .asyncName => [.word "async",.lp,.rp]

def rhsTerms : Callee → List Lexeme
  | .object => [.word "g",.lp,.rp,.semi]
  | .asyncName => [.number 1,.semi]

def expression (fn : Callee) : Reader Operator
  | ⟨.word "for",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (op,t) ← match ← take (lhs fn) ts with
      | ⟨.word "in",_⟩ :: rest => some (Operator.forIn,rest)
      | ⟨.word "of",_⟩ :: rest => some (Operator.forOf,rest)
      | _ => none
    return (op,← take [.lb,.number 1,.rb,.rp,.lc,.rc] t)
  | ⟨.increment,_⟩ :: ts => do
    return (.pre,← take [.semi] (← take (lhs fn) ts))
  | ts => do
    match ← take (lhs fn) ts with
    | ⟨.eq,_⟩ :: rest => return (.store,← take (rhsTerms fn) rest)
    | ⟨.addEq,_⟩ :: rest => return (.add,← take (rhsTerms fn) rest)
    | ⟨.increment,false⟩ :: ⟨.semi,_⟩ :: rest => return (.post,rest)
    | _ => none

def assertion (fn : Callee) : Reader Action := fun ts => do
  let t ← take [.word "assert",.dot,.word "throws",.lp] ts
  let (reference,t) ← match t with
    | ⟨.word "ReferenceError",_⟩ :: rest => some (true,rest)
    | ⟨.word "TypeError",_⟩ :: rest => some (false,rest)
    | _ => none
  let (op,t) ← expression fn (← take [.comma,.word "function",.lp,.rp,.lc] t)
  return (⟨op,reference⟩,← take [.rc,.rp,.semi] t)

def probes (hasRight : Bool) : Nat → Tokens → Option (List Claim)
  | _,[] => some []
  | n+1,ts => do
    let t ← take [.word "assert",.lp] ts
    let (expected,t) := match t with
      | ⟨.bang,_⟩ :: rest => (false,rest)
      | _ => (true,t)
    let (cell,t) ← match t with
      | ⟨.word "fCalled",_⟩ :: rest => some (Cell.called,rest)
      | ⟨.word "fValueOfCalled",_⟩ :: rest => some (Cell.converted,rest)
      | ⟨.word "gCalled",_⟩ :: rest => if hasRight then some (Cell.right,rest) else none
      | _ => none
    let tail ← probes hasRight n (← take [.rp,.semi] t)
    return ⟨cell,expected⟩ :: tail
  | 0,_ => none

def sequence : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | n+1,ts => do
    let (a,t) ← assertion .asyncName ts
    return a :: (← sequence n t)
  | 0,_ => none

def assignments : Operator → Bool
  | .add | .store => true
  | _ => false

def parse (ts : Tokens) : Option Program := do
  match ts with
  | ⟨.word "function",_⟩ :: t =>
    let rest ← take [.word "async",.lp,.rp,.lc,.rc] t
    let (a,t) ← assertion .asyncName rest
    return .contextual a (← sequence t.length t)
  | _ =>
    let t ← hook ts
    let hasRight := match t with | ⟨.word "var",_⟩ :: _ => true | _ => false
    let (a,t) ← assertion .object (← if hasRight then right t else some t)
    guard (hasRight == assignments a.op)
    let cs ← probes hasRight t.length t
    guard (!cs.isEmpty)
    return .hooks a cs

end JsProof.Test262.AnnexCallTarget

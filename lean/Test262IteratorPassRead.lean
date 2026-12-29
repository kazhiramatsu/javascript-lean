import Test262IteratorPassValues

/-! A for-of factory binds the current primitive. Borrowed method
groups retain the exact method name read in each declaration. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorPass
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader scalar distinct)
open PrototypeGuards (consume lines)
open PrototypeGlobals (finish)
open IteratorInputs (Atom)
open IteratorEager (assertion)

abbrev lexAll := IteratorAdapt.lexAll

def primitive (ts : Input) : Option (Atom × Input) := do
  let (a,t) ← IteratorAdapt.arg ts
  match a with
  | .scalar _ | .symbol _ => return (a,t)
  | _ => none

def items : Nat → Reader (List Atom)
  | _,.rb :: ts => some ([],ts)
  | 0,_ => none
  | n+1,ts => do
    let (v,t) ← primitive ts
    if let .rb :: tail := t then return ([v],tail)
    let (vs,u) ← items n (← consume [.comma] t)
    return (v::vs,u)

def factory (fn : String) (ts : Input) : Option Program := do
  let .lp :: .word param :: .rp :: t := ts | none
  guard (distinct [fn,param])
  let .word x :: t ← consume [.arrow,.word "Iterator",.dot,.word "from",.lp,.lc,
    .word "next",.colon,.lp,.rp,.arrow,.word param,.comma,.rc,.rp,.semi,
    .word "for",.lp,.word "let"] t | none
  guard (distinct [fn,x])
  let (a::vs,t) ← items 12 (← consume [.word "of",.lb] t) | none
  let t ← assertion (← consume [.rp,.lc] t)
  let t ← consume [.word fn,.lp,.word x,.rp,.dot,.word "next",.lp,.rp,.comma] t
  let (goal,t) ← match t with
    | .word y :: tail => do
      if y == x then some (none,tail) else do
        let (v,u) ← scalar t
        some (some v,u)
    | _ => do
      let (v,u) ← scalar t
      some (some v,u)
  let [.rc] ← finish t | none
  return .each (a::vs) goal

def receiver : Reader Receiver
  | .word "Object" :: .lp :: .number n :: .rp :: ts => some (.box (.ofNat n),ts)
  | .lc :: .rc :: ts => some (.object,ts)
  | ts => do
    let (d,t) ← scalar ts
    return (.datum d,t)

def attempts (x : String) : Nat → Reader (List Receiver)
  | n+1,.word "assert" :: ts => do
    let (v,.rp :: t) ← receiver (← consume [.dot,.word "throws",.lp,.word "TypeError",
      .comma,.lp,.rp,.arrow,.word x,.dot,.word "call",.lp] ts) | none
    let (vs,u) ← attempts x n (← finish t)
    return (v :: vs,u)
  | _,ts => some ([],ts)

def groups (cls : String) : Nat → List String → Input → Option (List Borrow)
  | _,_,[] => some []
  | n+1,names,.word "const" :: .word x :: ts => do
    guard (distinct (x::names))
    let .word name :: .semi :: rest ← consume [.eq,.word "Iterator",.dot,.word "from",
      .lp,.word "new",.word cls,.lp,.rp,.rp,.dot] ts | none
    let q ← IteratorLive.request name
    let (v::vs,t) ← attempts x 12 rest | none
    return ⟨q,v::vs⟩ :: (← groups cls n (x::names) t)
  | _,_,_ => none

def decode : Input → Option Program
  | .word "const" :: .word fn :: .eq :: t => factory fn t
  | .word "class" :: .word cls :: .lc :: t => do
    let (spec,tail) ← IteratorLive.definition true t
    guard spec.leave.isNone
    let q :: qs ← groups cls 6 [cls] tail | none
    return .borrow spec.next (q::qs)
  | _ => none

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (lines ts && IteratorInputs.arrows ts) = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorPass

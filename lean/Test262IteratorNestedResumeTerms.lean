import Test262IteratorNestedResumeRun

/-! Method selectors, fallback arrows, and observations before and
after a nested request. Free identifiers are resolved independently of
the formals local to the method table. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.IteratorNestedResume
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume bool)
open IteratorEager (assertion)
open IteratorPlan (Method)

def lookup : Reader Method := fun ts => do
  let (x,t) ← IteratorLazy.param ts
  let .word name :: u ← consume [.word x,.dot] t | none
  let m ← Method.ofName name
  match m with
  | .map | .filter | .flatMap => return (m,u)
  | _ => none

def entry (pairs : Bool) : Reader Entry := fun ts => do
  if pairs then
    let (m,.comma :: t) ← lookup (← consume [.lb] ts) | none
    let (.callable code none,.rb :: u) ← IteratorLazy.actionArg t | none
    return (⟨m,some code⟩,u)
  let (m,t) ← lookup ts
  return (⟨m,none⟩,t)

def entries (pairs : Bool) : Nat → Reader (List Entry)
  | _,.rb :: .semi :: t => some ([],t)
  | 0,_ => none
  | n+1,t => do
    let (e,u) ← entry pairs t
    if let .rb :: .semi :: rest := u then return ([e],rest)
    let (es,rest) ← entries pairs n (← consume [.comma] u)
    return (e::es,rest)

def throws (id : String) :=
  consume [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .lp,.rp,.arrow,.word id,.dot,.word "next",.lp,.rp,.rp,.semi]

def flagTest (name : String) : Reader Bool := fun ts => do
  let .word b :: t ← consume [.word name,.comma] (← assertion ts) | none
  return (← bool b,← PrototypeGlobals.finish t)

def one (id result bitName : String) : Reader Request := fun ts => do
  let t ← IteratorQuota.nextCall id ts
  if let some (b,t) := flagTest bitName t then
    let (goal,t) ← IteratorQuota.observation result t
    return (.result goal (some b),t)
  let (goal,t) ← IteratorQuota.observation result t
  if let some (b,t) := flagTest bitName t then return (.result goal (some b),t)
  return (.result goal none,t)

def more (id result bitName : String) : Nat → Reader (List Request)
  | _,[.rc] => some ([],[])
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← one id result bitName (← consume [.word result,.eq] t)
    let (xs,t) ← more id result bitName n t
    return (x::xs,t)

def header (id fn src : String) (ts : Input) : Option (String × Input) := do
  let (x,t) ← IteratorLazy.param (← consume [.word id,.eq,.word fn,.dot,.word "call",.lp,
    .word src,.comma] ts)
  return (x,t)

def handled (scope : List String) (id src fn row : String) (xs : List Nat) (ts : Input) :
    Option Plan := do
  let .word "let" :: .word markName :: .eq :: .word "false" :: .semi :: t := ts | none
  let (x,t) ← header id fn src t
  guard (distinct (x :: markName :: scope))
  let .number n :: t ← consume [.lc,.word "if",.lp,.word x,.word "=="] t | none
  let t ← throws id (← consume [.rp,.lc,.word markName,.eq,.word "true",.semi] t)
  let .word result :: .eq :: t ← consume [.rc,.word "return",.word row,.lb,.number 1,.rb,.lp,
    .word x,.rp,.semi,.rc,.rp,.semi,.word "let"] t | none
  guard (distinct (result :: markName :: scope))
  let (q,t) ← one id result markName t
  let (qs,[]) ← more id result markName 8 t | none
  return ⟨xs,some n,q::qs⟩

end JsProof.Test262.IteratorNestedResume

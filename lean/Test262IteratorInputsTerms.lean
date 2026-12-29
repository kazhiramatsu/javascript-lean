import Test262IteratorInputsRun

/-! Closed declarations. Bound names may not shadow intrinsics or
harness names. A callback's body is syntax checked, but a script
that actually reaches it is rejected by the dormant-call guard. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorInputs
open BoundInvocation (Input Reader scalar distinct)
open PrototypeGuards (consume)
open IteratorPlan (Method)

structure Names where
  iter : Option String := none
  fn : Option String := none

def arrows : Runtime.Tokens → Bool
  | ⟨.arrow,true⟩ :: _ => false
  | _ :: ts => arrows ts
  | [] => true

def identityBody (x y : String) (ts : Input) : Option Input := do
  guard (BoundInvocation.identifier x && x == y)
  return ts

def closure : Input → Option Input
  | .word x :: .arrow :: .word y :: rest
  | .lp :: .word x :: .rp :: .arrow :: .word y :: rest => identityBody x y rest
  | .lp :: .word x :: .comma :: .word y :: .rp :: .arrow :: rest => do
    guard (distinct [x,y])
    match rest with
    | .number 0 :: ts => some ts
    | _ => consume [.word x,.plus,.word y] rest
  | _ => none

def declarations (f : Option String) : Reader (Names × Local)
  | .word "const" :: .word x :: .eq :: t => do
    guard (distinct (x :: f.toList))
    let tail ← consume [.lb,.rb,.dot,.word "values",.lp,.rp,.semi] t
    return ((⟨some x,f⟩,.array),tail)
  | ts => some ((⟨none,f⟩,.none),ts)

def setup : Reader (Names × Local)
  | .word "class" :: .word cls :: ts => do
    let .word x :: tail ← consume [.word "extends",.word "Iterator",.lc,.word "next",
      .lp,.rp,.lc,.word "return",.lc,.word "done",.colon,.word "false",.comma,.word "value",
      .colon,.number 0,.rc,.semi,.rc,.rc,.word "const"] ts | none
    guard (distinct [cls,x])
    let rest ← consume [.eq,.word "new",.word cls,.lp,.rp,.semi] tail
    return ((⟨some x,none⟩,.custom),rest)
  | .word "const" :: .word f :: .eq :: ts => do
    guard (BoundInvocation.identifier f)
    match closure ts with
    | some (.semi :: tail) => declarations (some f) tail
    | _ => declarations none (.word "const" :: .word f :: .eq :: ts)
  | ts => some (({},.none),ts)

def atom (names : Names) : Reader Atom
  | .word "Symbol" :: .lp :: .str s :: .rp :: ts => some (.symbol (some s),ts)
  | .word "Symbol" :: .lp :: .rp :: ts => some (.symbol none,ts)
  | .word "new" :: .word "Symbol" :: .lp :: .str s :: .rp :: ts => some (.newSymbol s,ts)
  | .lc :: .rc :: ts => some (.plain,ts)
  | .lc :: .word "next" :: .colon :: ts => do
    let (d,.rc :: tail) ← scalar ts | none
    return (.broken d,tail)
  | .lb :: .rb :: .dot :: .word "values" :: .lp :: .rp :: ts => some (.iterator,ts)
  | .lb :: .rb :: ts => some (.array,ts)
  | .word "Iterator" :: .dot :: .word "prototype" :: ts => some (.prototype,ts)
  | ts => do
    if let some tail := closure ts then return (.fn,tail)
    if let .word x :: tail := ts then
      if names.fn == some x then return (.fn,tail)
      if names.iter == some x then return (.shared,tail)
    let (d,tail) ← scalar ts
    return (.scalar d,tail)

def arguments (n : Names) (style : Style) (self : Atom) (m : Method) : Reader Request
  | .rp :: rest => some (⟨style,m,self,none,none⟩,rest)
  | ts => do
    let (a,t) ← atom n ts
    if let .comma :: more := t then
      guard (decide (m = .reduce))
      let (d,.rp :: tail) ← scalar more | none
      return (⟨style,m,self,some a,some d⟩,tail)
    let .rp :: tail := t | none
    return (⟨style,m,self,some a,none⟩,tail)

def via (n : Names) (style : Style) (m : Method) (ts : Input) : Option (Request × Input) := do
  let (self,t) ← atom n ts
  match t with
  | .rp :: rest => return (⟨style,m,self,none,none⟩,rest)
  | .comma :: tail => arguments n style self m tail
  | _ => none

def method (x : String) : Option Method := do
  let m ← Method.ofName x
  guard (!m.suspends || decide (m = .map))
  return m

def request (n : Names) (bindOnly : Bool) : Reader Request
  | .word "Iterator" :: .dot :: .word "prototype" :: .dot :: .word m :: .dot ::
      .word callName :: .lp :: ts => do
    guard (callName == (if bindOnly then "bind" else "call"))
    via n (if bindOnly then .bound else .explicitCall) (← method m) ts
  | ts => do
    guard (!bindOnly)
    let (self,.dot :: .word m :: .lp :: tail) ← atom n ts | none
    arguments n .direct self (← method m) tail

end JsProof.Test262.IteratorInputs

import Test262IteratorGuestHelperReplay

/-! Preserve the source names used by the foreign constructor,
both destructured methods, receivers, close flags and observations.
Every call in both loops is bound to its own lexical declaration. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorGuestHelper
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader scalar distinct)
open PrototypeGuards (consume bool lines)
open IteratorGuest (header declaration doneRead arrayRead closing)

abbrev lexAll := IteratorGuest.lexAll

structure Names where
  errorClass : String
  cls : String
  check : String
  realm : String
  table : String

structure Scope where
  method : String
  source : String
  helper : String

def inspector : Reader String
  | .word "function" :: .word name :: t => do
    let t ← consume [.lp,.lc,.word "done",.comma,.word "value",.rc,.comma,
      .word "expectedDone",.comma,.word "expectedValue",.rp,.lc] t
    let t ← consume [.word "expectedDone",.rp,.semi] (← doneRead t)
    let t ← consume [.word "expectedValue",.rp,.semi,.rc] (← arrayRead t)
    return (name,t)
  | _ => none

def beginLoop (n : Names) (operation : String) (ts : Input) : Option (Scope × Input) := do
  let t ← header n.table ts
  let .word method :: .rc :: .eq :: t ← consume [.word "const",.lc,.word operation,.colon] t
    | none
  let t ← consume [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "new",.word n.realm,
    .dot,.word "Array",.lp,.rp,.dot,.word "values",.lp,.rp] t
  let .word "const" :: .word i :: .eq :: t ← consume [.lb,.word "method",.rb,.lp,.word "arg",
    .rp,.rp,.semi] t | none
  let .word "const" :: .word j :: .eq :: t ← consume [.word "new",.word n.cls,.lp,.rp,.semi] t
    | none
  guard (distinct [n.errorClass,n.cls,n.check,n.realm,n.table,"method","arg",method,i,j])
  let t ← consume [.word i,.lb,.word "method",.rb,.lp,.word "arg",.rp,.semi] t
  return (⟨method,i,j⟩,t)

def observeCall (n : Names) (s : Scope) (ts : Input) :
    Option (IteratorFrom.ObjectResult × Input) := do
  let .word b :: .comma :: t ← consume [.word n.check,.lp,.word s.method,.dot,
    .word "call",.lp,.word s.helper,.rp,.comma] ts | none
  let (v,.rp :: .semi :: t) ← scalar t | none
  return (⟨← bool b,v⟩,t)

def readFlag (i : String) (ts : Input) : Option (Bool × Input) := do
  let .word b :: .rp :: .semi :: t ← consume [.word "assert",.dot,.word "sameValue",.lp,
    .word i,.dot,.word "closed",.comma] ts | none
  return (← bool b,t)

def decode : Input → Option Program
  | .word "class" :: .word err :: .word "extends" :: .word "Error" :: .lc :: .rc :: t => do
    let ((cls,.custom (.constant done value) (some field)),t) ← IteratorQuota.classDecl t | none
    let (check,t) ← inspector t
    let (g,t) ← IteratorRealmError.guest t
    let ((name,qs),t) ← declaration t
    let n := Names.mk err cls check g name
    let (a,t) ← beginLoop n "next" t
    let (next,.rc :: t) ← observeCall n a t | none
    let (b,t) ← beginLoop n "return" t
    let (before,t) ← readFlag b.source t
    let (finish,t) ← observeCall n b t
    let (after,[.rc]) ← readFlag b.source t | none
    return ⟨⟨done,value,field⟩,qs,next,before,finish,after⟩
  | _ => none

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (lines ts && IteratorInputs.arrows ts) = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorGuestHelper

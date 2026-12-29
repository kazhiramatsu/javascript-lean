import Test262IteratorResultCopyRun

/-! Two lexical scopes. In the identity case the method returns
the object bound outside the class, including its extra property.
The empty case requires two stable bindings in the inner array. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorResultCopy
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct scalar)
open PrototypeGuards (consume bool lines)
open IteratorLazy (declaration outer)

abbrev lexAll := IteratorEager.lexAll

def expect (id field : String) :=
  consume [.word "assert",.dot,.word "sameValue",.lp,.word id,.dot,.word field,.comma]

def empty : Input → Option Program
  | .word "class" :: .word cls :: t => do
    let t ← consume [.word "extends",.word "Iterator",.lc,.word "next",.lp,.rp,.lc,.word "return",
      .lc,.word "done",.colon,.word "true",.rc,.semi,.rc,.rc] t
    let .word "const" :: .word i :: .eq :: t := t | none
    let .word "const" :: .word arr :: .eq :: t ← consume [.word "new",.word cls,.lp,.rp,.semi] t
      | none
    let t ← consume [.lb,.rb,.dot,.word "values",.lp,.rp,.semi] t
    let names := [cls,i,arr]
    let ((name,qs),t) ← declaration names t
    let (method,t) ← outer names name t
    let .word it :: t ← consume [.word "for",.lp,.word "const"] t | none
    let .word "const" :: .word result :: .eq :: t ← consume [.word "of",.lb,.word i,
      .comma,.word arr,.rb,.rp,.lc] t | none
    guard (qs.length ≤ 5 && distinct (it::result::method::name::names))
    let t ← consume [.word method,.lp,.word it,.rp,.dot,.word "next",.lp,.rp,.semi] t
    let .word b :: .rp :: .semi :: t ← expect result "done" t | none
    let (v,[.rp,.semi,.rc,.rc]) ← scalar (← expect result "value" t) | none
    return ⟨.empty ⟨← bool b,v⟩,qs⟩
  | _ => none

def objectLiteral : Reader (String × Literal)
  | .word "const" :: .word name :: .eq :: .lc :: .word "done" :: .colon :: .word b :: t => do
    let (v,t) ← scalar (← consume [.comma,.word "value",.colon] t)
    let (tag,.rc :: .semi :: t) ← scalar (← consume [.comma,.word "testProperty",.colon] t) | none
    return ((name,⟨← bool b,v,tag⟩),t)
  | _ => none

def shared (ts : Input) : Option Program := do
  let ((ref,x),.word "class" :: .word cls :: t) ← objectLiteral ts | none
  let t ← consume [.word "extends",.word "Iterator",.lc,.word "next",.lp,.rp,.lc,.word "return",
    .word ref,.semi,.rc,.rc] t
  let ((name,qs),t) ← declaration [ref,cls] t
  let (method,.word "const" :: .word i :: .eq :: t) ← outer [ref,cls] name t | none
  let .word "const" :: .word j :: .eq :: t ← consume [.word "new",.word cls,.lp,.rp,.semi] t
    | none
  let .word "const" :: .word out :: .eq :: t ← consume [.word method,.lp,.word i,.rp,.semi] t
    | none
  guard (qs.length ≤ 5 && distinct [ref,cls,name,method,i,j,out])
  let t ← consume [.word j,.dot,.word "next",.lp,.rp,.semi] t
  let .word b :: .rp :: .semi :: t ← consume [.word "assert",.dot,.word "sameValue",.lp,
    .word out,.word "==",.word ref,.comma] t | none
  let (tag,[.rp,.semi,.rc]) ← scalar (← expect out "testProperty" t) | none
  return ⟨.repeated x (← bool b) tag,qs⟩

def decode : Input → Option Program
  | t@(.word "class" :: _) => empty t
  | t => shared t

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (lines ts && IteratorInputs.arrows ts) = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorResultCopy

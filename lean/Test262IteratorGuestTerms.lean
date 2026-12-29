import Test262IteratorGuestLazyRun
import Test262IteratorQuota

/-! One reader for array literals of method/argument pairs. Method
names are decoded string values. Only side-effect-free arguments
are supported. The binding used in a callback must be its own. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorGuest
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume bool)
open IteratorPlan (Method)

abbrev lexAll := IteratorQuota.lexAll

def param : Reader Param
  | .word "Infinity" :: t => some (.infinity,t)
  | .number n :: t => do
    guard (n ≤ 9007199254740991)
    return (.finite n,t)
  | .word arg :: .arrow :: t => do
    guard (BoundInvocation.identifier arg)
    match t with
    | .word "true" :: rest => return (.truth,rest)
    | .word x :: rest => do
      guard (arg == x)
      return (.identity,rest)
    | .lb :: rest => return (.wrap,← consume [.word arg,.rb] rest)
    | _ => none
  | _ => none

def supports : Method → Param → Bool
  | .drop,.finite _ | .take,.finite _ | .drop,.infinity | .take,.infinity
  | .map,.identity | .map,.truth | .filter,.truth | .filter,.identity
  | .flatMap,.wrap => true
  | _,_ => false

def row : Reader Row
  | .lb :: .str label :: .comma :: t => do
    let m ← IteratorPlan.methods.find? (fun m => decide (GeneratorMeta.str m.label =
      Objects.Value.primitive (.text label)))
    guard m.suspends
    let (p,.rb :: t) ← param t | none
    guard (supports m p)
    return (⟨m,p⟩,t)
  | _ => none

def bodyRows : Nat → Reader (List Row)
  | _,.rb :: .semi :: t => some ([],t)
  | 0,_ => none
  | n+1,t => do
    let (q,t) ← row t
    match t with
    | .rb :: .semi :: tail => return ([q],tail)
    | .comma :: tail => do
      let (qs,tail) ← bodyRows n tail
      return (q :: qs,tail)
    | _ => none

def declaration : Reader (String × List Row)
  | .word "const" :: .word name :: .eq :: .lb :: t => do
    let (qs,t) ← bodyRows 5 t
    guard (!qs.isEmpty)
    return ((name,qs),t)
  | _ => none

def header (name : String) := consume [.word "for",.lp,.word "const",.lb,.word "method",.comma,
  .word "arg",.rb,.word "of",.word name,.rp,.lc]

def doneRead := consume [.word "assert",.dot,.word "sameValue",.lp,.word "done",.comma]

def arrayRead := consume [.word "assert",.dot,.word "sameValue",.lp,.word "Array",.dot,
  .word "isArray",.lp,.word "value",.rp,.word "?",.word "value",.lb,.number 1,.rb,
  .colon,.word "value",.comma]

def closing := consume [.rp,.semi]

end JsProof.Test262.IteratorGuest

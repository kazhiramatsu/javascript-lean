import Test262EnumerationIntrinsicRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.EnumerationIntrinsic
open BoundInvocation (Reader Input scalar)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)

def method : String → Option Method
  | "keys" => some .keys
  | "entries" => some .entries
  | "values" => some .values
  | "getOwnPropertyDescriptors" => some .descriptors
  | "getOwnPropertyDescriptor" => some .descriptor
  | _ => none

def failure : String → Option Failure
  | "RangeError" => some .range
  | "Test262Error" => some .test
  | _ => none

def raises : Reader Thrower
  | .lc :: .word "throw" :: .word "new" :: .word name :: .lp :: .str msg ::
    .rp :: .semi :: .rc :: ts => do return (⟨← failure name,msg⟩,ts)
  | _ => none

def getter : Reader Access
  | .word "get" :: .word x :: .lp :: .rp :: ts => do
    guard (BoundInvocation.identifier x)
    let (b,rest) ← raises ts
    return (⟨x,b⟩,rest)
  | _ => none

def abrupt (name : String) (ts : Input) : Option Program := do
  guard (BoundInvocation.identifier name)
  let (first,.comma :: next) ← getter ts | none
  let (second,tail) ← getter next
  guard (first.name != second.name)
  let .word ctor :: t ← consume [.rc,.semi,.word "assert",.dot,.word "throws",.lp] tail | none
  let .word action :: rest ← consume [.comma,.word "function",.lp,.rp,.lc,.word "Object",
    .dot] t | none
  let [] ← consume [.lp,.word name,.rp,.semi,.rc,.rp,.semi] rest | none
  let kind ← match ← method action with
    | .entries => some Objects.Enumerate.Kind.entries
    | .values => some .values
    | _ => none
  return .abrupt ⟨first,second,kind,← failure ctor⟩

def argumentValue : Reader Argument
  | .lc :: .word x :: .colon :: ts => do
    guard (BoundInvocation.identifier x)
    let (d,.rc :: rest) ← scalar ts | none
    return (.object [(x,d)],rest)
  | ts => do
    let (d,rest) ← scalar ts
    guard (!d.nullish)
    return (.scalar d,rest)

def assertion := consume [.word "assert",.dot,.word "sameValue",.lp]

def inner : Reader Method
  | .word "keys" :: .lp :: .word "Object" :: .dot :: .word "getOwnPropertyDescriptors" ::
    .lp :: ts => some (.descriptors,ts)
  | .word "keys" :: .lp :: ts => some (.keys,ts)
  | .word "values" :: .lp :: ts => some (.values,ts)
  | .word "entries" :: .lp :: ts => some (.entries,ts)
  | _ => none

def count (msg : Values.Text) (c : Change) (ts : Input) : Option Program := do
  let .word "Object" :: .dot :: next ← assertion ts | none
  let (m,rest) ← inner next
  let (a,.rp :: more) ← argumentValue rest | none
  let tail ← if m == .descriptors then consume [.rp] more else some more
  let .dot :: .word "length" :: .comma :: .number n :: after := tail | none
  let [] ← finish after | none
  return .tamper ⟨msg,c,m,a,n⟩

end JsProof.Test262.EnumerationIntrinsic

import Test262WrapperTagRun

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.WrapperTag
open BoundInvocation (Input Reader)
open WrapperInheritance (Wrapper wrapper argument)
open PrototypeGlobals (finish)
open PrototypeGuards (consume)

abbrev lexAll := ObjectBox.lexAll

def scalar : Reader Scalar
  | .number n :: ts => some (.numeric n,ts)
  | .word "false" :: ts => some (.boolean false,ts)
  | .word "true" :: ts => some (.boolean true,ts)
  | _ => none

def comparison (name : String) (ts : Input) : Option (Scalar × Input) := do
  let (x,rest) ← scalar (← consume [.word "assert",.lp,.word name,.dot,.word "prototype",
    .word "=="] ts)
  return (x,← finish rest)

def changes (name : String) : Reader Edit
  | .word "delete" :: ts => do
    return (.erase,← consume [.word name,.dot,.word "prototype",.dot,
      .word "toString",.semi] ts)
  | ts => do
    let rest ← consume [.word name,.dot,.word "prototype",.dot,.word "toString",.eq,
      .word "Object",.dot,.word "prototype",.dot,.word "toString",.semi] ts
    return (.replace,rest)

def lastTag (receiver : Input) (ts : Input) : Option Values.Text := do
  let body ← consume [.word "assert",.dot,.word "sameValue",.lp] ts
  let .str tag :: tail ← consume [.dot,.word "toString",.lp,.rp,.comma]
    (← consume receiver body) | none
  let [] ← finish tail | none
  return tag

def prototype (name : String) (ty : Values.Text) (ts : Input) : Option Program := do
  let w ← wrapper name
  let (rhs,start) ← match ← finish ts with
    | all@(.word "assert" :: _) => do
      let (x,rest) ← comparison name all
      some (some x,rest)
    | rest => some (none,rest)
  let (edit,tail) ← changes name start
  let tag ← lastTag [.word name,.dot,.word "prototype"] tail
  return ⟨w,.prototype ty rhs edit tag⟩

def inherited (name : String) (ts : Input) : Option Program := do
  let w ← wrapper name
  let .word id :: .eq :: .word "new" :: .word ctor :: .lp :: args ← consume
    [.dot,.word "prototype",.dot,.word "toString",.semi,.word "var"] ts | none
  guard (NumberSurface.localName id && ctor == name)
  let (n,.semi :: body) ← argument args | none
  return ⟨w,.inherited n (← lastTag [.word id] body)⟩

end JsProof.Test262.WrapperTag

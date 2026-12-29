import Test262IntrinsicPresenceCall

/-! A complete direct own-property call and a literal SameValue
expectation. The decoded text must round-trip to the property key. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IntrinsicPresence
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take word Reader)

abbrev lexAll := IntrinsicOwn.lexAll

def holder (ts : Tokens) : Option (List String × Tokens) := do
  let (base,ts) ← word ts
  let (owner,ts) := match take [.dot,.word "prototype"] ts with
    | none => ([base],ts)
    | some tail => ([base,"prototype"],tail)
  guard (directOwner owner)
  return (owner,ts)

def operation : Reader Bool
  | ⟨.word "hasOwnProperty",_⟩::ts => some (false,ts)
  | ⟨.word "propertyIsEnumerable",_⟩::ts => some (true,ts)
  | _ => none

def expected : Reader Bool
  | ⟨.word "true",_⟩::ts => some (true,ts)
  | ⟨.word "false",_⟩::ts => some (false,ts)
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let (owner,ts) ← holder ts
  let (enumerable,ts) ← operation (← take [.dot] ts)
  let ⟨.str raw,_⟩::ts ← take [.lp] ts | none
  guard (raw.all (fun u => u < 128))
  let name := String.ofList (raw.map Char.ofNat)
  guard (GeneratorMeta.ascii name = raw)
  let (want,ts) ← expected (← take [.rp,.comma] ts)
  let [] ← ProxyCall.Read.assertionEnd ts | none
  return ⟨⟨owner,name⟩,enumerable,want⟩

end JsProof.Test262.IntrinsicPresence

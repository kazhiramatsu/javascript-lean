import Test262ErrorIntegrityRun
import Test262ProtoRealmTerms

/-! Read the same fresh instance in both integrity calls. Constructor
message arguments are restricted to absent, undefined and string. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ErrorIntegrity
open Objects
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take name word Reader)

abbrev lexAll := ProtoRealm.lexAll

def message : Reader ErrorFamily.Message
  | ⟨.rp,_⟩ :: t => some (.absent,t)
  | ⟨.word "undefined",_⟩ :: ⟨.rp,_⟩ :: t => some (.undef,t)
  | ⟨.str text,_⟩ :: ⟨.rp,_⟩ :: t => some (.given text,t)
  | _ => none

def method : Reader Integrity.Level
  | ⟨.word "freeze",_⟩ :: t => some (.frozen,t)
  | ⟨.word "seal",_⟩ :: t => some (.sealed,t)
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← name (← take [.word "var"] ts)
  guard ((ErrorFamily.Family.read x).isNone && x != "Object" && x != "assert" && x != "undefined")
  let (constructor,t) ← word (← take [.eq,.word "new"] t)
  let f ← ErrorFamily.Family.read constructor
  let (m,t) ← message (← take [.lp] t)
  let (level,t) ← method (← take [.semi,.word "Object",.dot] t)
  let t ← take [.lp,.word x,.rp,.semi,.word "assert",.lp] t
  let (b,t) := match take [.bang] t with
    | some t => (false,t)
    | none => (true,t)
  let query := match level with | .frozen => "isFrozen" | .sealed => "isSealed"
  let t ← take [.word "Object",.dot,.word query,.lp,.word x,.rp] t
  let t := match t with | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: rest => rest | _ => t
  let [] ← take [.rp,.semi] t | none
  return ⟨f,m,level,b⟩

end JsProof.Test262.ErrorIntegrity

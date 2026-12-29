import Test262JSONStringProxySyntax

/-! Bind aliases at declaration time. An immediately revoked handle
is usable only through its own proxy field. Access to a live wrapper
uses its binding directly. Assertion expressions cannot install or
revoke a proxy, capture the revoker, or branch on handler identity. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.JSONStringProxy
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)

def observation (env : Env) : Reader Statement
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (a,.comma :: .str result :: ts) ← arguments env ts | none
    return (.test a (.text result),← finish ts)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: ts => do
    let ts ← consume [.word "TypeError",.comma,.word "function",.lp,.rp,.lc] ts
    let (a,.semi :: .rc :: ts) ← arguments env ts | none
    return (.test a .typeError,← finish ts)
  | _ => none

def creation (ctor : String) (foreign : Bool) (env : Env) (name : String) (ts : Input) :
    Option ((Statement × Form) × Input) := do
  guard (BoundInvocation.distinct (name :: env.map Prod.fst) && name != ctor)
  let (form,ts) ← match ts with
    | .word "new" :: .word "Proxy" :: .lp :: tail =>
      if foreign then none else some (Form.direct,tail)
    | .word owner :: .dot :: .word "revocable" :: .lp :: tail =>
      if owner = ctor then some (Form.revoked foreign,tail) else none
    | _ => none
  let (target,.comma :: ts) ← term env 32 ts | none
  let (style,.rp :: .semi :: ts) ← handlerStyle ts | none
  guard (compatible style target)
  let rest ← match form with
    | .direct => some ts
    | .revoked _ => consume [.word name,.dot,.word "revoke",.lp,.rp,.semi] ts
  return ((.make name target style form,form),rest)

def statements (ctor : String) (foreign : Bool) : Nat → Env → Bool → Input → Option Program
  | 0,_,_,_ => none
  | _+1,env,seen,[] => if seen && !env.isEmpty then some [] else none
  | n+1,env,seen,.word "var" :: .word name :: .eq :: ts => do
    let ((s,form),ts) ← creation ctor foreign env name ts
    return s :: (← statements ctor foreign n ((name,form)::env) seen ts)
  | n+1,env,_,ts => do
    guard (!env.isEmpty)
    let (s,ts) ← observation env ts
    return s :: (← statements ctor foreign n env true ts)

def parse (tokens : Runtime.Tokens) : Option Program := do
  statements "Proxy" false 257 [] false (← JSONReviver.separated tokens)

end JsProof.Test262.JSONStringProxy

import Test262ComputedOrderRead

/-!
Object.keys, own names and own symbols are separate queries. Keep every expected element, call receiver and argument order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedOrder
open Values (Text Datum Number)
open Objects
open Classes.WithComputed (Prim constantBody putMethod keyOf applyAccess)

namespace Read

def access : Tokens → Option (Atom × Tokens)
  | ⟨.dot,_⟩::t => plain t
  | ⟨.lb,_⟩::t => do
    let (v,t) ← atom t
    pure (v,← take [.rb] t)
  | _ => none

def query (s : Site) (ts : Tokens) : Option (Query × Tokens) := do
  let t ← take [.word "Object",.dot] ts
  let (kind,t) ← match t with
    | ⟨.word "keys",_⟩::t => some (Query.keys,t)
    | ⟨.word "getOwnPropertyNames",_⟩::t => some (Query.names,t)
    | ⟨.word "getOwnPropertySymbols",_⟩::t => some (Query.symbols,t)
    | _ => none
  let t ← match s with
    | .literal => take [.lp,.word "object",.rp] t
    | .instance => take [.lp,.word "C",.dot,.word "prototype",.rp] t
    | .staticClass => take [.lp,.word "C",.rp] t
  pure (kind,t)

def wanted (env : Env) : Tokens → Option (Key × Tokens)
  | ⟨.text s,_⟩::t => some (.string s,t)
  | ⟨.word "sym1",_⟩::t => if env.symbols then some (symbolKey false,t) else none
  | ⟨.word "sym2",_⟩::t => if env.symbols then some (symbolKey true,t) else none
  | _ => none

def moreKeys (env : Env) : Nat → Tokens → Option (List Key × Tokens)
  | _,⟨.rb,_⟩::t => some ([],t)
  | 0,_ => none
  | n+1,ts => do
    let (k,t) ← wanted env ts
    match t with
    | ⟨.rb,_⟩::t => pure ([k],t)
    | ⟨.comma,_⟩::t => do
      let (ks,t) ← moreKeys env n t
      pure (k::ks,t)
    | _ => none

def endAssert : Tokens → Option Tokens
  | ⟨.comma,_⟩::⟨.text _,_⟩::t => take [.rp,.semi] t
  | ts => take [.rp,.semi] ts

def same (s : Site) (ts : Tokens) : Option (Probe × Tokens) := do
  match ts with
  | ⟨.word "Object",_⟩::_ => do
    let (q,t) ← query s ts
    let (v,t) ← number (← take [.dot,.word "length",.comma] t)
    pure (.length q v,← endAssert t)
  | _ => do
    let t ← match s with
      | .literal => take [.word "object"] ts
      | .instance => take [.word "new",.word "C",.lp,.rp] ts
      | .staticClass => take [.word "C"] ts
    let (key,t) ← access t
    let (invoke,t) ← match t with
      | ⟨.lp,_⟩::⟨.rp,_⟩::t => some (true,t)
      | _ => some (false,t)
    let (v,t) ← text (← take [.comma] t)
    pure (.read key invoke v,← endAssert t)

def probe (env : Env) (s : Site) (ts : Tokens) : Option (Probe × Tokens) := do
  let t ← take [.word "assert",.dot] ts
  match t with
  | ⟨.word "sameValue",_⟩::⟨.lp,_⟩::t => same s t
  | ⟨.word "compareArray",_⟩::⟨.lp,_⟩::t => do
    let (kind,t) ← query s t
    let t ← take [.comma,.lb] t
    let (ks,t) ← moreKeys env t.length t
    pure (.array kind ks,← endAssert t)
  | _ => none

def observations (env : Env) (s : Site) : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (a,t) ← probe env s ts
    pure (a::(← observations env s n t))

end Read

def parse (ts : Tokens) : Option Program := do
  let (env,t) ← Read.prelude ts
  let (site,t) ← Read.target t
  let (items,t) ← Read.more site t.length t
  guard (!items.isEmpty)
  let probes ← Read.observations env site t.length t
  guard (!probes.isEmpty)
  pure ⟨env,site,items,probes⟩

end JsProof.Test262.ComputedOrder

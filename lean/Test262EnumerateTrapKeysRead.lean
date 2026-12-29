import Test262EnumerateTrapKeysTerms

/-! A closed, line-sensitive Script profile. The two arrow bodies must
refer to the actual outer bindings. The fixed rest and local key names
cannot shadow a top-level declaration. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.EnumerateTrapKeys
open Values Objects
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take word Reader)

structure Names where
  log : String
  list : String
  target : String
  handler : String
  result : String
  sym : String

def expected (n : Names) : Reader Objects.Value
  | ⟨.number i,_⟩ :: t => if i ≤ 9007199254740991 then some (num i,t) else none
  | ⟨.str s,_⟩ :: t => some (.primitive (.text s),t)
  | ⟨.word x,_⟩ :: t => do
    let v ← [(n.target,.object target),(n.handler,.object handler),
      (n.list,.object arrayLike),(n.sym,.symbol 0)].lookup x
    return (v,t)
  | _ => none

def index (ts : Tokens) : Option (Nat × Tokens) := do
  let (i,t) ← natural (← take [.lb] ts)
  return (i,← take [.rb] t)

def aspect : Reader Aspect
  | ⟨.word "name",_⟩ :: t => some (.name,t)
  | ⟨.word "receiver",_⟩ :: t => some (.receiver,t)
  | ⟨.word "args",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "length",_⟩ :: t => some (.argc,t)
  | ⟨.word "args",_⟩ :: t => do
    let (i,t) ← index t
    return (.arg i,t)
  | _ => none

def query (n : Names) (ts : Tokens) : Option (Query × Tokens) := do
  let (x,t) ← word ts
  guard (x == n.log || x == n.result)
  match t with
  | ⟨.dot,_⟩ :: ⟨.word "length",_⟩ :: more =>
    return (if x == n.log then .count else .array Assign.lengthKey,more)
  | _ =>
    let (i,t) ← index t
    if x == n.result then return (.array (Assign.indexKey i),t)
    let (a,t) ← aspect (← take [.dot] t)
    return (.event i a,t)

def assertions (n : Names) : Nat → Tokens → Option (List Expect)
  | 0,_ => none
  | _+1,[] => some []
  | fuel+1,t => do
    let (q,t) ← query n (← take [.word "assert",.dot,.word "sameValue",.lp] t)
    let (v,t) ← expected n (← take [.comma] t)
    return ⟨q,v⟩ :: (← assertions n fuel (← take [.rp,.semi] t))

def distinct : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

def parse (ts : Tokens) : Option Program := do
  let (log,t) ← binding ts
  let (sym,t) ← binding (← take [.lb,.rb,.semi] t)
  let (_,t) ← str (← take [.word "Symbol",.lp] t)
  let (dest,t) ← binding (← take [.rp,.semi] t)
  let (prop,t) ← name (← take [.lc] t)
  guard (prop != "__proto__")
  let (v,t) ← yes (← take [.colon] t)
  let (list,t) ← binding (← take [.rc,.semi] t)
  let ((label,names),t) ← listLiteral log sym t
  let (desc,t) ← binding t
  let (table,t) ← descriptorLiteral sym t
  let (traps,t) ← binding (← take [.semi] t)
  let (a,t) ← arrow log "ownKeys" false (← take [.lc] t)
  let t ← take [.word list,.semi,.rc,.semi,.rc,.comma] t
  let (b,t) ← arrow log "getOwnPropertyDescriptor" true t
  let t ← take [.word desc,.lb,.word "name",.rb,.semi,.rc,.semi,.rc,.rc,.semi] t
  let (recv,t) ← binding t
  let (answer,t) ← binding (← take [.word "new",.word "Proxy",.lp,.word dest,.comma,
    .word traps,.rp,.semi] t)
  guard (distinct [log,sym,dest,list,desc,traps,recv,answer])
  let t ← take [.word "Object",.dot,.word "keys",.lp,.word recv,.rp,.semi] t
  let qs ← assertions ⟨log,list,dest,traps,answer,sym⟩ 96 t
  guard (!qs.isEmpty)
  return ⟨⟨key prop,v,label,names,table,a,b⟩,qs⟩

end JsProof.Test262.EnumerateTrapKeys

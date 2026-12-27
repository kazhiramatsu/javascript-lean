import Test262YieldSpreadRead

/-!
One exact launch path ties the requested method to its source declaration. Assertions before launch are limited to private names on the declared constructor, prototype and instance.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldSpread
open Values Objects

def Home.names : Home → List String
  | .plain fn _ => [fn]
  | .extracted c alias => [c.name,alias]
  | .hidden c _ inst => c.name :: inst.toList

def Home.callee : Home → List Kind
  | .plain fn _ | .extracted _ fn => [.word fn]
  | .hidden c _ inst => [.word (inst.getD c.name),.dot,.word c.method]

def Setup.names (s : Setup) : List String :=
  s.counter :: s.reserved.toList ++ (s.array.map Prod.fst).toList

def distinct : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && distinct xs

def Program.valid (p : Program) : Bool :=
  p.setup.counter == p.definition.body.counter &&
  distinct (p.iterator :: p.setup.names ++ p.definition.home.names)

namespace Read

def message : Tokens → Option Tokens
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: ts => do semi (← eat [.rp] ts)
  | ts => do semi (← eat [.rp] ts)

def absent (ts : Tokens) : Option (Probe × Tokens) := do
  let ts ← eat [.word "assert",.lp,.bang,.word "Object",.dot,.word "prototype",
    .dot,.word "hasOwnProperty",.dot,.word "call",.lp] ts
  let (x,ts) ← name ts
  let (proto,ts) := match eat [.dot,.word "prototype"] ts with
    | some more => (true,more)
    | none => (false,ts)
  let ⟨.comma,_⟩ :: ⟨.str key,_⟩ :: ⟨.rp,_⟩ :: tail := ts | none
  return (⟨x,proto,key⟩,← message tail)

def probes : Nat → Reader (List Probe)
  | 0,_ => none
  | n+1,ts => do
    if let some (p,tail) := absent ts then
      let (ps,tail) ← probes n tail
      return (p :: ps,tail)
    return ([],ts)

def access : Nat → Reader (List Access)
  | 0,_ => none
  | n+1,⟨.dot,_⟩ :: ⟨.word k,_⟩ :: ts => do
    guard (Realm.scriptIdentifier k)
    let (rest,ts) ← access n ts
    return (.field k :: rest,ts)
  | n+1,⟨.lb,_⟩ :: ⟨.number i,_⟩ :: ⟨.rb,_⟩ :: ts => do
    guard (i < 64)
    let (rest,ts) ← access n ts
    return (.index i :: rest,ts)
  | _+1,ts => some ([],ts)

def term (ts : Tokens) : Option (Term × Tokens) := do
  if let some (v,tail) := primitive ts then return (.datum v,tail)
  if let some tail := eat [.word "Object",.dot,.word "keys",.lp] ts then
    let (x,tail) ← name tail
    let (path,tail) ← access 6 tail
    return (.keyCount x path,← eat [.rp,.dot,.word "length"] tail)
  let (x,ts) ← name ts
  let (path,ts) ← access 6 ts
  return (.read x path,ts)

def test (ts : Tokens) : Option (Test × Tokens) := do
  if let some (p,tail) := absent ts then return (.absent p,tail)
  let ts ← eat [.word "assert"] ts
  if let some tail := eat [.lp,.word "Array",.dot,.word "isArray",.lp] ts then
    let (v,tail) ← term tail
    return (.isArray v,← message (← eat [.rp] tail))
  let ⟨.dot,_⟩ :: ⟨.word method,_⟩ :: ⟨.lp,_⟩ :: tail := ts | none
  let (x,ts) ← term tail
  let (y,ts) ← term (← eat [.comma] ts)
  let ts ← message ts
  if method == "sameValue" then return (.same true x y,ts)
  if method == "notSameValue" then return (.same false x y,ts)
  guard (method == "compareArray")
  return (.compareArray x y,ts)

def input (ts : Tokens) : Option (Input × Tokens) := do
  if let some (vs,tail) := array ts then return (.array vs,tail)
  if let some tail := eat [.lc] ts then
    let (ps,tail) ← separated entry .rc 17 tail
    return (.object ps,tail)
  let (r,ts) ← term ts
  return (.term r,ts)

def next (iter : String) (ts : Tokens) : Option (Input × Tokens) := do
  let ts ← eat [.word iter,.dot,.word "next",.lp] ts
  if let some tail := eat [.rp] ts then return (.term (.datum .undef),← semi tail)
  let (v,ts) ← input ts
  return (v,← semi (← eat [.rp] ts))

def command (iter : String) (ts : Tokens) : Option (Command × Tokens) := do
  if let some (t,tail) := test ts then return (.test t,tail)
  if let some (a,tail) := next iter ts then return (.next .ignore a,tail)
  let (declaration,ts) := match eat [.word "var"] ts with
    | some tail => (true,tail)
    | none => (false,ts)
  let (x,ts) ← name ts
  let ts ← eat [.eq] ts
  if let some (a,tail) := next iter ts then return (.next (.save declaration x) a,tail)
  guard declaration
  let (v,ts) ← term ts
  return (.alias x v,← semi ts)

def commands (iter : String) : Nat → Tokens → Option (List Command)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,ts => do
    let (cmd,tail) ← command iter ts
    return cmd :: (← commands iter n tail)

end Read

def parse (ts : Tokens) : Option Program := do
  let (setup,ts) ← Read.setup ts
  let (d,ts) ← Read.definition ts
  let (ps,ts) ← Read.probes 9 ts
  let (it,ts) ← Read.name (← Read.eat [.word "var"] ts)
  let ts ← Read.eat ([.eq] ++ d.home.callee ++ [.lp,.rp]) ts
  let cs ← Read.commands it 65 (← Read.semi ts)
  let p : Program := ⟨setup,d,ps,it,cs⟩
  guard p.valid
  return p

theorem parsed {ts p} (ok : parse ts = some p) : p.valid = true := by
  rw [parse] at ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,yes,ok⟩ := unpack ok
  cases ok
  exact allowed yes
end JsProof.Test262.YieldSpread

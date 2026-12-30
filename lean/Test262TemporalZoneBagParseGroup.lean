import Test262TemporalZoneBagParseCall

/-!
Scopes in this fragment consist of one constructor binding, a
sequence of primitive initializers and assignments, and isolated
iteration bindings. Only a mutable binding admits a later assignment.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneBag
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Bag Atom Stored Access Clean)
open TemporalInvalid (Realm Site Live text)
open ZoneString (Zone label)
open ISO.Bounds (zoneNS)
open TemporalZone (Expected Form Zones)
open TemporalTransfer (Bound)
open TemporalTransfer (Endpoints Output record)

namespace Reader
open TemporalLex (take word string arrow)
open TemporalZone.Read (items expected)

def point (name : String) (raw : Option Text) (ts : Tokens) : Option (Point × Tokens) := do
  let t ← take [.word "const",.word name,.eq,.word "new",.word "Temporal",.dot,
    .word "ZonedDateTime",.lp] ts
  let (.big n,t) ← TemporalConstruct.literal t | none
  let t ← take [.comma] t
  let (x,t) ← match raw with
    | none => string t
    | some x => do pure (x,← take [.word "expectedTimeZone"] t)
  return (← Point.read name n x,← take [.rp,.semi] t)

def initial (k : Kind) (name : String) (ts : Tokens) : Option (Option Point × Tokens) := do
  if k = .create then return (none,ts)
  if let some t := take [.word "const",.word "expectedTimeZone",.eq] ts then
    let (v,t) ← string t
    let (p,t) ← point name (some v) (← take [.semi] t)
    return (some p,t)
  let (p,t) ← point name none ts
  return (some p,t)

def array (ts : Tokens) : Option (List Text × Tokens) := do
  items 128 (← take [.lb] ts)

def each (k : Kind) (name : String) (xs : List Text) (ts : Tokens) :
    Option (Block × Tokens) := do
  let t ← take [.dot,.word "forEach",.lp,.lp,.word "timeZone",.rp] ts
  let (as_,t) ← actions k name "result" (← take [.lc] (← arrow t))
  return (⟨.each,xs,as_,false⟩,← take [.rc,.rp,.semi] t)

def repeated (k : Kind) (name : String) (ts : Tokens) : Option (Block × Tokens) := do
  if let some t := take [.word "for",.lp,.word "const",.word "timeZone",.word "of"] ts then
    let (xs,t) ← array t
    let (as_,t) ← actions k name "result" (← take [.rp,.lc] t)
    return (⟨.forOf,xs,as_,false⟩,← take [.rc] t)
  let (xs,t) ← array ts
  each k name xs t

def assign (id : String) (ts : Tokens) : Option (Text × Tokens) := do
  let (v,t) ← string (← take [.word id,.eq] ts)
  return (v,← take [.semi] t)

def named (k : Kind) (name result : String) (ts : Tokens) : Option (Block × Tokens) := do
  let (x,t) ← assign "timeZone" ts
  let (as_,t) ← actions k name result t
  return (⟨.standalone,[x],as_,false⟩,t)

def names : Kind → List String
  | .create => ["result1","result2","result3","result4","result5"]
  | .compare => ["result"]
  | _ => List.replicate 6 "result"

def more (k : Kind) (name : String) : List String → Tokens → Option (List Block)
  | _,[] => some []
  | [],_ => none
  | x::xs,ts => do
    let (b,t) ← named k name x ts
    return b::(← more k name xs t)

def simple (k : Kind) (ts : Tokens) : Option (List Group) := do
  let (p,t) ← initial k "instance" ts
  if let some (b,[]) := repeated k "instance" t then return [⟨p,[b]⟩]
  if let some t := take [.word "const"] t then
    let (b,[]) ← named k "instance" "result" t | none
    return [⟨p,[b]⟩]
  let (b,t) ← named k "instance" "result" (← take [.word "let"] t)
  if let some (c,t) := repeated k "instance" t then
    if k = .compare then
      let (d,[]) ← repeated k "instance" t | none
      return [⟨p,[b,c,d]⟩]
    return [⟨p,b::c::(← more k "instance" (names k) t)⟩]
  let (c,[]) ← named k "instance" "result1" t | none
  guard (c.items.all fun a => match a.goal with | .raises => true | _ => false)
  return [⟨p,[b,c]⟩]

end Reader

end JsProof.Test262.TemporalZoneBag

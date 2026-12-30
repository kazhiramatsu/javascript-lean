import Test262TemporalZoneBagParseGroup

/-!
Read the complete program after dispatch. In particular, reconstruct
the lexical binding of each time zone across successive assignments
and isolate a constructor inside a forEach callback.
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

def namedArray (ts : Tokens) : Option (List Text × Tokens) := do
  let (xs,t) ← array (← take [.word "const",.word "invalidStrings",.eq] ts)
  return (xs,← take [.semi] t)

def negative (k : Kind) (ts : Tokens) : Option (List Group) := do
  if k = .compare then
    let (p,t) ← initial k "datetime" ts
    let (xs,t) ← namedArray t
    let (g,[]) ← each k "datetime" xs (← take [.word "invalidStrings"] t) | none
    return [⟨p,[g]⟩]
  let (xs,t) ← namedArray ts
  let (p,t) ← initial k "instance" t
  let (g,[]) ← each k "instance" xs (← take [.word "invalidStrings"] t) | none
  return [⟨p,[g]⟩]

def callback (ts : Tokens) : Option (List Group) := do
  let (xs,t) ← array ts
  let t ← take [.dot,.word "forEach",.lp,.lp,.word "timeZone",.rp] t
  let t ← take [.lc,.word "const",.word "epoch",.eq,.word "new",.word "Temporal",
    .dot,.word "ZonedDateTime",.lp] (← arrow t)
  let (.big n,t) ← TemporalConstruct.literal t | none
  guard (n = 0)
  let t ← take [.comma,.word "timeZone",.rp,.semi] t
  let (a,t) ← actions .compare "epoch" "result" t
  let [] ← take [.rc,.rp,.semi] t | none
  return [⟨none,[⟨.each,xs,a,true⟩]⟩]

def single (k : Kind) (name : String) (ts : Tokens) : Option (Group × Tokens) := do
  let (p,t) ← point name none ts
  let (a,x,t) ← assertTrue k name true t
  return (⟨some p,[⟨.standalone,[x],[a],false⟩]⟩,t)

def inlinePair (k : Kind) (ts : Tokens) : Option (List Group) := do
  let (p,t) ← single k "instance1" ts
  let (q,[]) ← single k "instance2" t | none
  return [p,q]

def dates (k : Kind) (ts : Tokens) : Option (List Group) := do
  guard k.op.proto
  let (v,t) ← assign "expectedTimeZone" (← take [.word "let"] ts)
  let (a,t) ← point "instance1" (some v) t
  let (x,t) ← named k "instance1" "result1" (← take [.word "let"] t)
  let (y,t) ← repeated k "instance1" t
  let (z,t) ← named k "instance1" "result2" t
  let (v,t) ← assign "expectedTimeZone" t
  let (b,t) ← point "instance2" (some v) t
  let (w,t) ← named k "instance2" "result3" t
  let (v,t) := (assign "expectedTimeZone" t).getD (v,t)
  let (c,t) ← point "instance3" (some v) t
  let (u,t) ← named k "instance3" "result4" t
  let (l,t) ← named k "instance3" "result5" t
  let (m,[]) ← named k "instance3" "result6" t | none
  return [⟨some a,[x,y,z]⟩,⟨some b,[w]⟩,⟨some c,[u,l,m]⟩]

def method : Tokens → Option Kind
  | [] => none
  | ⟨.js .dot,_⟩::⟨.js (.word "from"),_⟩::_ => some .create
  | ⟨.js .dot,_⟩::⟨.js (.word "compare"),_⟩::_ => some .compare
  | ⟨.js .dot,_⟩::⟨.js (.word "equals"),_⟩::_ => some .equal
  | ⟨.js .dot,_⟩::⟨.js (.word "since"),_⟩::_ => some .since
  | ⟨.js .dot,_⟩::⟨.js (.word "until"),_⟩::_ => some .until
  | _::t => method t

def read (k : Kind) (ts : Tokens) : Option (List Group) := do
  if (take [.word "let",.word "expectedTimeZone"] ts).isSome then dates k ts
  else if (take [.word "const",.word "instance1"] ts).isSome then inlinePair k ts
  else if (take [.word "const",.word "invalidStrings"] ts).isSome ||
      (take [.word "const",.word "datetime"] ts).isSome then negative k ts
  else if k = .compare && (take [.lb] ts).isSome then callback ts
  else simple k ts

end Reader

def parse (ts : Tokens) : Option Program := do
  let k ← Reader.method ts
  return ⟨k,← Reader.read k ts⟩

end JsProof.Test262.TemporalZoneBag

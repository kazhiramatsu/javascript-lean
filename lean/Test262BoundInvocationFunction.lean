import Test262BoundInvocationTerms

/-! Parse the lexical declarations, receiver expression and primitive
argument lists. The same identifier must name the target at the bind
site. Duplicate and shadowing declarations are checked after parsing. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.BoundInvocation
open Values (Datum Text)

def values : Nat → Reader (List Datum)
  | 0,_ => none
  | n+1,ts => do
    let (v,tail) ← scalar ts
    match tail with
    | .rp :: rest => return ([v],rest)
    | .comma :: more =>
      let (vs,rest) ← values n more
      return (v :: vs,rest)
    | _ => none

def arguments : Reader (List Datum)
  | .rp :: ts => some ([],ts)
  | ts => values 128 ts

def fieldName : Reader Text
  | .word x :: ts => some (Assignments.ascii x,ts)
  | .str s :: ts => some (s,ts)
  | _ => none

def fields : Nat → Reader (List Field)
  | _,.rc :: ts => some ([],ts)
  | 0,_ => none
  | n+1,ts => do
    let (k,.colon :: more) ← fieldName ts | none
    guard (ordinary k)
    let (d,tail) ← scalar more
    match tail with
    | .rc :: rest => return ([⟨k,d⟩],rest)
    | .comma :: xs =>
      let (entries,rest) ← fields n xs
      return (⟨k,d⟩ :: entries,rest)
    | _ => none

def outer : Reader (Option Local)
  | .word "var" :: .word id :: .eq :: .lc :: more => do
    guard (identifier id)
    let (fs,.semi :: rest) ← fields 16 more | none
    return (some ⟨id,fs⟩,rest)
  | ts => some (none,ts)

def inheritField : Reader (Option Field)
  | .word "Object" :: .dot :: .word "prototype" :: .dot :: .word name :: .eq :: more => do
    let k := Assignments.ascii name
    guard (ordinary k)
    let (d,.semi :: rest) ← scalar more | none
    return (some ⟨k,d⟩,rest)
  | ts => some (none,ts)

def parameters : Nat → Reader (List String)
  | _,.rp :: ts => some ([],ts)
  | 0,_ => none
  | _+1,.word x :: .rp :: rest => some ([x],rest)
  | n+1,.word x :: .comma :: more => do
    let (xs,tail) ← parameters n more
    return (x :: xs,tail)
  | _+1,_ => none

def writes (id : String) : Nat → Reader (List (Text × Term))
  | _,.word "return" :: .word x :: .semi :: .rc :: rest => do
    guard (x == id)
    return ([],rest)
  | n+1,.word x :: .dot :: .word name :: .eq :: more => do
    let k := Assignments.ascii name
    guard (x == id && ordinary k)
    let (t,.semi :: xs) ← term more | none
    let (steps,tail) ← writes id n xs
    return ((k,t) :: steps,tail)
  | _,_ => none

def returnValue : Reader Body
  | .word "var" :: .word name :: .eq :: .lc :: .rc :: .semi :: more => do
    guard (identifier name)
    let (steps,tail) ← writes name 16 more
    return (.record name steps,tail)
  | .word "return" :: .word "new" :: .word "Boolean" :: .lp :: more => do
    let (t,.rp :: .semi :: .rc :: tail) ← term more | none
    return (.boxed t,tail)
  | .word "return" :: more => do
    let (t,.semi :: .rc :: tail) ← term more | none
    return (.plain t,tail)
  | _ => none

def target : Reader Function
  | .word "var" :: .word name :: .eq :: .word "function" :: .lp :: more => do
    let (params,.lc :: body) ← parameters 32 more | none
    let (ret,.semi :: tail) ← returnValue body | none
    return (⟨name,params,ret⟩,tail)
  | _ => none

def receiverArg (alias : Option Local) : Reader Receiver
  | .lc :: ts => do
    let (fs,rest) ← fields 16 ts
    return (.literal fs,rest)
  | .word x :: ts => do
    let some obj := alias | none
    guard (obj.name == x)
    return (.named x,ts)
  | _ => none

def boundList (alias : Option Local) : Reader (Receiver × List Datum)
  | .rp :: rest => some ((.absent,[]),rest)
  | .comma :: more => do
    let (receiver,tail) ← receiverArg alias more
    match tail with
    | .rp :: rest => return ((receiver,[]),rest)
    | .comma :: args =>
      let (xs,rest) ← values 128 args
      return ((receiver,xs),rest)
    | _ => none
  | _ => none

def wrapper (fn : Function) (alias : Option Local) : Reader (String × Receiver × List Datum)
  | .word "var" :: .word name :: .eq :: .word "Function" :: .dot :: .word "prototype" ::
    .dot :: .word "bind" :: .dot :: .word "call" :: .lp :: .word actual :: more => do
    guard (actual == fn.name)
    let (pair,.semi :: tail) ← boundList alias more | none
    return ((name,pair),tail)
  | .word "var" :: .word name :: .eq :: .word actual :: .dot :: .word "bind" :: .lp :: more => do
    guard (actual == fn.name)
    let xs := match more with
      | .rp :: _ => more
      | _ => .comma :: more
    let (pair,.semi :: tail) ← boundList alias xs | none
    return ((name,pair),tail)
  | _ => none

end JsProof.Test262.BoundInvocation

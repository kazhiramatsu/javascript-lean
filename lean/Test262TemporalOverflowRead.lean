import Test262TemporalOverflowSyntax

/-!
Read constructed values, complete arrays, loop variables and each
call site. Diagnostics must reference the in-scope string binding.
The name of the duration argument is checked independently of the
presence of its declaration.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverflow
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalTypes (Part Stored Clean)
open TemporalConstruct (Input)
open TemporalTypes (Bag Access)
open TemporalDefault (Amount Slot Allocated)
open Values (Number Text)

namespace Read
open TemporalLex (Reader word take string)

def item : Reader Item := fun ts => do
  if let some (x,t) := TemporalConstruct.construct ts then return (.temporal x,t)
  if let some (x,t) := TemporalTypes.Read.literal ts then return (.fields x,t)
  let (x,t) ← string ts
  return (.text x,t)

def items : Nat → Reader (List Item)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb] ts then return ([],t)
    let (v,t) ← item ts
    if let some t := take [.rb] t then return ([v],t)
    let (xs,t) ← items n (← take [.comma] t)
    return (v::xs,t)

def options : Reader (List Text) := fun ts => do
  let t ← take [.word "const",.word "badOverflows",.eq,.lb] ts
  let (values,t) ← TemporalOptions.Read.strings 32 t
  return (values,← take [.semi] t)

def beginLoop (x y : String) (ts : Tokens) :=
  take [.word "for",.lp,.word "const",.word x,.word "of",.word y,.rp,.lc] ts

def loop (ts : Tokens) : Option Tokens := do
  let (false,t) ← TemporalInvalid.Read.beginAssert (← beginLoop "overflow" "badOverflows" ts)
    | none
  return t

def finish (ts : Tokens) : Option Tokens := do
  TemporalOptions.Read.finish .overflow (← take [.comma,.lc,.word "overflow",.rc] ts)

def factory (ts : Tokens) : Option Program := do
  let (label,t) ← word (← take [.word "const"] ts)
  guard (label = "validItems" ∨ label = "validValues")
  let (xs,t) ← items 16 (← take [.eq,.lb] t)
  let (opts,t) ← options (← take [.semi] t)
  let x := if label == "validItems" then "item" else "value"
  let (family,t) ← TemporalLex.family (← loop (← beginLoop x label t))
  let t ← take [.dot,.word "from",.lp,.word x] t
  let [] ← take [.rc] (← finish t) | none
  return ⟨.factory family xs,opts⟩

def argument : Reader Argument := fun ts => do
  if let some t := take [.word "duration"] ts then return (.duration,t)
  let (xs,t) ← TemporalTypes.Read.literal ts
  return (.literal xs,t)

def method (ts : Tokens) : Option Program := do
  let (x,t) ← TemporalDefault.Read.receiver ts
  let (d,t) ← if let some u := take [.word "const",.word "duration",.eq] t then do
      let (amount,t) ← TemporalConstruct.construct u
      pure (some amount,← take [.semi] t)
    else pure (none,t)
  let (opts,t) ← options t
  let (key,t) ← word (← take [.word x.name,.dot] (← loop t))
  let choices : List TemporalInvalid.Op := [.add,.subtract,.withFields]
  let op ← choices.find? (fun v => v.name == key)
  let (arg,t) ← argument (← take [.lp] t)
  let [] ← finish t | none
  return ⟨.method x d op arg,opts⟩

end Read

def parse (ts : Tokens) : Option Program := Read.factory ts <|> Read.method ts

end JsProof.Test262.TemporalOverflow

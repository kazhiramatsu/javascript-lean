import Test262TemporalDurationInfinityRun

/-!
Read both sweeps and the method between them. Match the static or
instance target, the sign, the arguments and the local counter reset
in each callback. A line terminator cannot split a postfix update,
the arrow or the return statement in the method body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationInfinity
open Objects Objects.Temporal
open Values (Text Number)
open TemporalInvalid (Realm Site Fixture Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean)
open TemporalInfinity (Sign Supply Holds Fetch entry overflow)

abbrev Tokens := TemporalLex.Tokens
open TemporalLex (Reader take arrow)
open TemporalInfinity.Parser (binder each done)
open TemporalDurationReject.Read (items)
open TemporalFraction.Read (field target)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'1'::'0'::'_'::'0'::'0'::'0'::cs => do
    guard (!cs.head?.any idPart)
    return ⟨.js (.number 10000),line⟩ :: (← scan n false cs)
  | n+1,line,c::cs => do
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan n next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan n false t)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported duration conversion token"

namespace Read

def setup : Reader Origin := fun ts => do
  if let some (b,t) := binder "instance" ts then
    guard (b.input.family = Family.duration)
    return (.duration b.input.args,t)
  if let some t := take [.word "const",.word "instance",.eq] ts then
    let (f,t) ← TemporalLex.family t
    if f = Family.instant then
      let t ← take [.dot,.word "fromEpochMilliseconds",.lp] t
      let ⟨.js (.number ms),_⟩::rest := t | none
      return (.epoch ms,← take [.rp,.semi] rest)
    let (xs,t) ← TemporalTypes.Read.literal (← take [.dot,.word "from",.lp] t)
    return (.record f xs,← take [.rp,.semi] t)
  return (.absent,ts)

def sign : Reader Sign
  | ⟨.js (.word "Infinity"),_⟩::ts => some (.pos,ts)
  | ⟨.js .minus,_⟩::⟨.js (.word "Infinity"),_⟩::ts => some (.neg,ts)
  | _ => none

def method : Reader Sign := fun ts => do
  let t ← take [.word "let",.word "calls",.eq,.number 0,.semi,.word "const",.word "obj",.eq,
    .lc,.word "valueOf",.lp,.rp,.lc,.word "calls"] ts
  let ⟨.js .increment,false⟩::t := t | none
  let t ← take [.semi,.word "return"] t
  let ⟨_,false⟩::_ := t | none
  let (s,t) ← sign t
  return (s,← take [.semi,.rc,.rc,.semi] t)

def beginLoop (nested hook : Bool) (ts : Tokens) : Option Tokens := do
  let t ← if nested then each "overflow" (← take [.word "overflows"] ts) else some ts
  let t ← each "field" (← take [.word "fields"] t)
  if hook then take [.word "calls",.eq,.number 0,.semi] t else some t

def readCall (o : Origin) (nested hook : Bool) : Reader (Site × Option Sign) := fun ts => do
  let t ← beginLoop nested hook ts
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] t
  let (s,t) ← target o.binding (← arrow t)
  let t ← take [.lc,.lb,.word "field",.rb,.colon] t
  let (v,t) ← if hook then do
      pure (none,← take [.word "obj"] t)
    else do
      let (n,t) ← sign t
      pure (some n,t)
  let t ← if nested then take [.rc,.comma,.lc,.word "overflow",.rc] t else take [.rc] t
  let t ← take [.rp,.rp,.semi] t
  let t ← if hook then do
      let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "calls",.comma,.number 1,.comma] t
      let (_,t) ← TemporalLex.string t
      take [.rp,.semi] t
    else some t
  let t ← done t
  return ((s,v),← if nested then done t else some t)

end Read

def parse (ts : Tokens) : Option Program := do
  let opts := take [.word "const",.word "overflows",.eq,.lb,.str (ascii "constrain"),
    .comma,.str (ascii "reject"),.rb,.semi] ts
  let t ← take [.word "const",.word "fields",.eq,.lb] (opts.getD ts)
  let (ks,t) ← items field 32 t
  let (o,t) ← Read.setup (← take [.semi] t)
  let ((site,some sign),t) ← Read.readCall o opts.isSome false t | none
  let (method,t) ← Read.method t
  guard (sign = method)
  let ((next,none),[]) ← Read.readCall o opts.isSome true t | none
  guard (site.op = next.op ∧ site.family = next.family)
  return ⟨site,o,ks,sign,opts.isSome⟩

end JsProof.Test262.TemporalDurationInfinity

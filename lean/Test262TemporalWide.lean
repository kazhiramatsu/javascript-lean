import Test262TemporalWideProgram

/-!
Keep decimal magnitude until conversion to a JavaScript Number. The
comparison uses SameValue, including the distinction between +0 and -0.
BigInt separators and a leading minus remain separate lexical rules.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWide
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.Resolution (Side)
open TemporalPrecision (Source Built Bag Pristine Seen)
open TemporalDelta (Pair site)
open TemporalRound (Held Created)
open TemporalUnitOrder (Actors Both Install left right)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Wide (Expected)
open IntrinsicOwn (HasSlot)

open TemporalLex (take word string endTest Reader)

abbrev Tokens := TemporalLex.Tokens

def digits (acc : Nat) : List Char → Nat × List Char
  | [] => (acc,[])
  | c::cs =>
    if digit c then digits (acc*10 + (c.toNat-48)) cs else (acc,c::cs)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    if let some (n,t) := TemporalInvalid.big c cs then
      return ⟨.big n,line⟩ :: (← scan fuel false t)
    if digit c && c != '0' then
      let (n,t) := digits (c.toNat-48) cs
      if n > 9007199254740991 then
        guard (n < 10^20 && !t.head?.any idPart)
        return ⟨.js (.number n),line⟩ :: (← scan fuel false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported wide difference token"
  | some ts => .ok ts

def signed : Reader Number := fun ts => do
  if let some u := take [.minus] ts then
    let (n,t) ← TemporalPrecision.Read.number u
    return (n.negate,t)
  TemporalPrecision.Read.number ts

def bindSource : Reader (String × Source) := fun ts => do
  let (id,t) ← word (← take [.word "const"] ts)
  guard (["dt1","dt2","i1","i2","z1","z2"].contains id)
  let (src,t) ← TemporalPrecision.Read.source (← take [.eq] t)
  return ((id,src),← take [.semi] t)

def assertion := take [.word "assert",.dot,.word "sameValue",.lp]

def parse (ts : Tokens) : Option Program := do
  let ((x,a),t) ← bindSource ts
  let ((y,b),t) ← bindSource t
  guard (x != y)
  let (method,t) ← word (← take [.word "const",.word "result",.eq,.word x,.dot] t)
  let since ← TemporalPrecision.Read.method method
  let t ← take [.lp,.word y,.comma,.lc,.word "largestUnit",.colon,
    .str (ascii "microseconds"),.rc,.rp,.semi] t
  let (micros,t) ← signed (← take [.word "result",.dot,.word "microseconds",.comma] (← assertion t))
  let (shown,t) ← string (← take [.word "result",.dot,.word "toString",.lp,.rp,.comma]
    (← assertion (← endTest t)))
  let (compared,t) ← signed (← take [.word "Temporal",.dot,.word "Duration",.dot,.word "compare",
    .lp,.word "result",.dot,.word "add",.lp,.lc,.word "microseconds",.colon,.number 1,.rc,.rp,
    .comma,.word "result",.rp,.comma] (← assertion (← endTest t)))
  let [] ← endTest t | none
  return ⟨a,b,since,⟨micros,shown,compared⟩⟩

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r fn, ∃ w z : World Unit, Global r p.address fn w ∧ Runs strict p r fn w z ∧ w.extendsHeap z

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have valid := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,valid,realized valid⟩

end JsProof.Test262.TemporalWide

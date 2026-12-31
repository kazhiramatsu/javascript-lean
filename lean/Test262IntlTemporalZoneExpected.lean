import Test262IntlTemporalZonePrefix

/-!
Read literal UTF-16 values and the two supported template substitutions
without evaluating formatter results. Keep the asserted objects and their
source labels in the parsed program.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalZone
open Values (Text Number)
open Objects


open Intl.TemporalZone
open Intl.DatePlain (Shape)
open Intl.Options (ascii)
open Intl.NumberSpan (Item Origin)
open IntlTemporalEra (Form)

open IntlDateFraction (take consume)
open JsProof.Test262.Runtime (Lexeme)

inductive Expected where
  | text (value : Text)
  | parts (items : List Item)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  form : Form
  assertions : List Expected
  deriving Repr, Lean.ToExpr

def units (s : Text) := s.all fun k => decide (k < 65536)

def splice (r : Bool) : Nat → List Char → Option Text
  | 0,_ => none
  | _+1,['`'] => some []
  | n+1,'$'::xs => do
    match consume (bytes "{usDayPeriodSpace}") xs with
    | some t => return 65536 :: (← splice r n t)
    | none =>
      guard r
      let t ← consume (bytes "{usDateRangeSeparator}") xs
      return 65537 :: (← splice r n t)
  | n+1,c::xs => do
    guard (c.toNat ≥ 32 && c.toNat < 127 && c ≠ '`' && c ≠ '\\')
    return c.toNat :: (← splice r n xs)
  | _,[] => none

def text (r : Bool) : Reader Text
  | ⟨.str s,_⟩::t => if units s then some (s,t) else none
  | ⟨.word name,_⟩::t => do
    let '`'::cs := bytes name | none
    return (← splice r (cs.length+1) cs,t)
  | _ => none

def source : Text → Option Origin
  | s => if s = Origin.start.name then some .start
    else if s = Origin.finish.name then some .finish
    else if s = Origin.shared.name then some .shared else none

def valueOf (r : Bool) : Reader Text
  | ⟨.word "usDayPeriodSpace",_⟩::t => some (codes.period,t)
  | ⟨.word "usDateRangeSeparator",_⟩::t => if r then some (codes.between,t) else none
  | ⟨.str s,_⟩::t => if units s then some (s,t) else none
  | _ => none

def record (r : Bool) (ts : Tokens) : Option (Item × Tokens) := do
  let ⟨.str k,_⟩::t ← take [.lc,.word "type",.colon] ts | none
  let (v,t) ← valueOf r (← take [.comma,.word "value",.colon] t)
  let (o,t) ← if r then do
    let ⟨.str s,_⟩::t ← take [.comma,.word "source",.colon] t | none
    pure (← source s,t)
    else some (Origin.shared,t)
  return (⟨k,v,o⟩,← take [.rc,.comma] t)

def fields (r : Bool) : Nat → Reader (List Item)
  | _,⟨.rb,_⟩::t => some ([],t)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← record r t
    let (xs,t) ← fields r n t
    return (x::xs,t)

def expected (m : Form) (ts : Tokens) : Option (Expected × Tokens) := do
  if m.parts then
    let (ps,t) ← fields m.range 24 (← take [.lb] ts)
    return (.parts ps,t)
  else
    let (s,t) ← text m.range ts
    return (.text s,t)
end JsProof.Test262.IntlTemporalZone

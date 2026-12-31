import Test262TemporalTypes

/-!
Read a direct assert.throws with an expression-bodied arrow. Keep the property bag even if a later required key is absent. Only unique, exact integer fields and the UTC literal are supported.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEarlyFields
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Caught)
open TemporalTypes (Part Bag Stored Clean Access Seen)
variable {S T : Type} {w t u z : World S} {i j : ObjectId} {f : Family}
variable {r : Realm} {strict : Bool} {xs : Bag} {ks : List Part}

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalLex.lexAll

def site (f : Family) : Site := ⟨f,.fromString⟩

structure Program where
  family : Family
  samples : List Bag
  deriving Lean.ToExpr

open TemporalLex (Reader take family arrow endTest)

def single : Reader (Family × Bag) := fun ts => do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] ts
  let (f,t) ← family (← arrow t)
  let (xs,t) ← TemporalTypes.Read.literal (← take [.dot,.word "from",.lp] t)
  return ((f,xs),← endTest (← take [.rp] t))

def parse (ts : Tokens) : Option Program := do
  let ((f,xs),t) ← single ts
  if t.isEmpty then return ⟨f,[xs]⟩
  let ((g,ys),[]) ← single t | none
  guard (f = g)
  return ⟨f,[xs,ys]⟩

def allowed : Family → Bool
  | .date | .dateTime | .monthDay | .yearMonth | .zonedDateTime => true
  | _ => false

def literal : Part × TemporalTypes.Atom → Bool
  | (k,.int z) => TemporalTypes.numberKey k && decide (z.natAbs ≤ 2^53)
  | (.timeZone,.text s) => decide (s = ascii "UTC")
  | _ => false

def bad (f : Family) (xs : Bag) :=
  TemporalTypes.admissible (TemporalTypes.fields false f) xs &&
    xs.all literal &&
    decide (TemporalTypes.scan xs (TemporalTypes.order false f) = some .range)

def check (p : Program) :=
  allowed p.family && (site p.family).target.admitted && !p.samples.isEmpty &&
    p.samples.all (bad p.family)

end JsProof.Test262.TemporalEarlyFields

import Test262TemporalDefaultFields
import Test262TemporalInvalidInvoke
import Test262TemporalTextRead

/-!
A common environment for repeated calls on a single binding.
A literal in the argument position is re-evaluated at each call.
Bound objects are retained in the initial environment. Only static
from, with and calendar-only add and subtract are admitted.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDefault
open Objects Objects.Temporal Objects.Temporal.Constrain
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalTypes (Part Stored Clean)
open TemporalConstruct (Input Literal)
open Values (Number Text)

open TemporalHelpers (Helper)

abbrev Tokens := TemporalLex.Tokens
def lexAll := TemporalInvalid.lexAll

inductive Amount where
  | instanceOf (x : Input)
  | record (xs : Parts)
  deriving Lean.ToExpr

inductive Source where
  | factory (f : Family) (fields : Parts)
  | update (x : Fixture) (fields : Option Parts)
  | change (x : Fixture) (sub : Bool) (d : Amount)
  deriving Lean.ToExpr

def Source.site : Source → Site
  | .factory f _ => ⟨f,.fromString⟩
  | .update x _ => ⟨x.input.family,.withFields⟩
  | .change x sub _ => ⟨x.input.family,if sub then .subtract else .add⟩

def Source.receiver : Source → Option Input
  | .factory .. => none
  | .update x _ | .change x .. => some x.input

def Source.bound : Source → Option Amount
  | .factory _ xs => some (.record xs)
  | .update _ xs => xs.map Amount.record
  | .change _ _ amt => some amt

def Source.zoned : Source → Bool
  | .change .. => false
  | src => decide (src.site.family = .zonedDateTime)

inductive Expect where
  | helper (fn : Helper) (values : List Literal)
  | same (field : String) (expected : Literal)
  deriving Lean.ToExpr

structure Row where
  localFields : Option Parts
  form : Form
  comparisons : List Expect
  deriving Lean.ToExpr

structure Program where
  src : Source
  rows : List Row
  deriving Lean.ToExpr

def Program.site (p : Program) := p.src.site

def Expect.needsHelper : Expect → Bool
  | .helper .. => true
  | _ => false

def Program.helper (p : Program) : Bool :=
  p.rows.any (fun r => r.comparisons.any Expect.needsHelper)

end JsProof.Test262.TemporalDefault

import ObjectTemporalTransferEpoch
import Test262TemporalZone

/-!
Keep the method, source receiver and sequence of binding scopes.
An unsupported spelling never succeeds as an expected error.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTransfer
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Transfer (Method classify epoch ready suffix six)
open Objects.Temporal.ZoneString (Zone Verdict label)
open ISO.Bounds (zoneNS)
open GeneratorMeta (V key ascii)
open TemporalZone (Expected Form Action Zones)
open TemporalInvalid (text)

structure Block where
  form : Form
  xs : List Text
  action : Action
  deriving Lean.ToExpr

structure Program where
  method : Method
  source : Option Input
  rows : List Block
  deriving Lean.ToExpr

def Program.initial (p : Program) : Option (Option Payload) := do
  let v ← match p.source with
    | some x => some <$> x.evaluate
    | none => some none
  guard (ready p.method v)
  return v

def accepted (m : Method) (v : Option Payload) (x : Text) (expected : Expected) (z : Zone) :=
  if m = .format then
    (Transfer.format v z).any fun s => decide (six s = expected.value x)
  else
    (epoch m v z).any fun n =>
      validInstant n && decide (label z = expected.value x)

def test (m : Method) (v : Option Payload) (a : Action) (x : Text) :=
  match classify m x, a with
  | some (.invalid _),.raises => true
  | some (.valid z),.observed _ expected => accepted m v x expected z
  | _,_ => false

def Block.check (m : Method) (v : Option Payload) (b : Block) :=
  decide (0 < b.xs.length ∧ b.xs.length ≤ Arrays.maxLength) &&
  b.xs.all (test m v b.action)

def check (p : Program) :=
  !p.rows.isEmpty && p.initial.any fun v => p.rows.all (Block.check p.method v)

abbrev Tokens := TemporalZone.Tokens
abbrev lexAll := TemporalZone.lexAll

end JsProof.Test262.TemporalTransfer

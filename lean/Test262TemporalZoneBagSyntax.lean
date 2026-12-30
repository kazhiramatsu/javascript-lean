import Test262TemporalZoneBagReadFields

/-!
A literal time zone can occur in the constructor or in an ordinary
property bag. The two positions use different grammars. Comparison
preserves argument order and default differences use hours.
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

structure Point where
  name : String
  n : Int
  raw : Text
  zone : Zone
  deriving Lean.ToExpr

def Point.read (name : String) (n : Int) (raw : Text) : Option Point := do
  let some (.valid z) := ZoneString.identifier raw | none
  return ⟨name,n,raw,z⟩

def Point.check (p : Point) :=
  validInstant p.n && decide (ZoneString.identifier p.raw = some (.valid p.zone))

inductive Goal where
  | raises
  | label (name : String) (expected : Expected)
  | zero (name : String)
  | equal
  | blank
  | completes
  deriving Lean.ToExpr

structure Item where
  civil : Civil
  reversed : Bool
  goal : Goal
  deriving Lean.ToExpr

structure Block where
  form : Form
  xs : List Text
  items : List Item
  dynamic : Bool := false
  deriving Lean.ToExpr

structure Group where
  peer : Option Point
  blocks : List Block
  deriving Lean.ToExpr

structure Program where
  kind : Kind
  groups : List Group
  deriving Lean.ToExpr

def blank (d : Duration) := d.fields.all (fun n => decide (n = 0))

def cmp (a b : Int) := if a < b then (-1 : Int) else if b < a then 1 else 0

def compared (rev : Bool) (p : Point) (n : Int) :=
  if rev then cmp p.n n else cmp n p.n

def difference (k : Kind) (p : Point) (n : Int) :=
  Exact.compute (decide (k = .since)) .hour (.zonedUTC p.n) (.zonedUTC n)

def outcome (k : Kind) (b : Option Point) (a : Item) (x : Text) (z : Zone) :=
  let n := a.civil.ns z
  match k,b,a.goal with
  | .create,none,.label _ e => decide (label z = e.value x)
  | .compare,some p,.zero _ => decide (compared a.reversed p n = 0)
  | .compare,some _,.completes => true
  | .equal,some p,.equal => decide (p.n = n ∧ p.zone = z)
  | .since,some p,.blank | .until,some p,.blank => (difference k p n).any blank
  | .since,some p,.completes | .until,some p,.completes => (difference k p n).isSome
  | _,_,_ => false

def passed (k : Kind) (b : Option Point) (a : Item) (x : Text) (v : ZoneString.Verdict) :=
  allowed a.civil x v &&
  match v,a.goal with
  | .invalid _,.raises => true
  | .valid z,_ => outcome k b a x z
  | _,_ => false

def test (k : Kind) (b : Option Point) (x : Text) (a : Item) :=
  (ZoneString.parse x).any (passed k b a x)

def setup (k : Kind) : Option Point → Bool
  | none => decide (k = .create)
  | some p => decide (k ≠ .create) && p.check

def runPeer (k : Kind) (b : Option Point) (dynamic : Bool) (x : Text) : Option (Option Point) := do
  if !dynamic then return b
  guard (k = .compare && b.isNone)
  return some (← Point.read "epoch" 0 x)

def visit (k : Kind) (b : Option Point) (g : Block) (x : Text) :=
  (runPeer k b g.dynamic x).any fun v => setup k v && g.items.all (test k v x)

def Block.check (k : Kind) (b : Option Point) (g : Block) :=
  decide (0 < g.xs.length ∧ g.xs.length ≤ Arrays.maxLength) &&
    !g.items.isEmpty && g.xs.all (visit k b g)

def Group.check (k : Kind) (g : Group) :=
  g.peer.all Point.check && !g.blocks.isEmpty && g.blocks.all (Block.check k g.peer)

def check (p : Program) :=
  !p.groups.isEmpty && p.groups.all (Group.check p.kind)

abbrev Tokens := TemporalZone.Tokens
abbrev lexAll := TemporalZone.lexAll

end JsProof.Test262.TemporalZoneBag

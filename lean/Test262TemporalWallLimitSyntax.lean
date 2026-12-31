import ObjectTemporalWallLimitRead
import Test262TemporalRelativeReject

/-!
Model one member invocation, a two-sided comparison, a four-policy loop followed by an offset override, or a Duration operation with relativeTo. These are diagnostic Scripts with a common mathematical range argument.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWallLimit
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Live Site Caught)
open TemporalRelativeReject (Method Action)
open WallLimit (Policy Boundary)
variable {S : Type} {w t v z : World S} {x : Text} {i j fn : ObjectId}
variable {strict : Bool} {r : Realm} {a : Action}

abbrev Tokens := TemporalLex.Tokens

-- A template marker cannot be written as an identifier. Reject
-- interpolation outside the exact loop binding.
def message (scope : Nat) : List Char → Option (Nat × List Char)
  | [] => none
  | '`'::cs => some (scope,cs)
  | '$'::'{'::'d'::'i'::'s'::'a'::'m'::'b'::'i'::'g'::'u'::'a'::'t'::'i'::'o'::'n'::'}'::cs =>
      message 1 cs
  | c::cs =>
    if c != '\\' && c != '$' && c.toNat >= 32 && c.toNat < 127 then message scope cs else none

def lexAll (s : String) : JsProof.Result Tokens :=
  match TemporalInvalid.scanWith (message 0) (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "invalid Temporal range assertion"

inductive Program where
  | member (op : TemporalInvalid.Op) (input : Input) (arg : Text)
  | compare (input : Input) (arg : Text)
  | factory (wall ignored : Text)
  | relative (first : Input) (second : Option Input) (method : Method) (unit arg : Text)
  deriving Lean.ToExpr

def Program.site : Program → Site
  | .member op .. => ⟨.zonedDateTime,op⟩
  | .compare .. => ⟨.zonedDateTime,.compare⟩
  | .factory .. => ⟨.zonedDateTime,.fromString⟩
  | .relative _ _ m .. => m.site

def modes : List Policy := [.compatible,.earlier,.later,.reject]

def name : Policy → Text
  | .compatible => ascii "compatible"
  | .earlier => ascii "earlier"
  | .later => ascii "later"
  | .reject => ascii "reject"

def action (m : Method) (unit : Text) : Action := ⟨m,unit,.string⟩

def partner (m : Method) (input : Option Input) :=
  match m,input with
  | .compare,some b => TemporalRelativeReject.prepared b
  | .round,none | .total,none => true
  | _,_ => false

def supported (op : TemporalInvalid.Op) := decide (op = .equals ∨ op = .since ∨ op = .until)

def check (p : Program) : Bool :=
  p.site.target.admitted && match p with
    | .member op a x =>
        supported op && TemporalInvalid.appropriate .zonedDateTime a && WallLimit.check false x
    | .compare a x => TemporalInvalid.appropriate .zonedDateTime a && WallLimit.check false x
    | .factory x y => WallLimit.check false x && WallLimit.check true y
    | .relative a b m u x =>
        TemporalRelativeReject.prepared a && partner m b && (action m u).checked &&
          WallLimit.check false x

end JsProof.Test262.TemporalWallLimit

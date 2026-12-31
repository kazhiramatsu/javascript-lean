import Test262TemporalRelativeShapeList

/-!
A restricted Script grammar binds distinct duration names. An assertion must use the declared operands in order. Only the bound primitive relativeTo may appear in a template substitution.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeShape
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site)
open TemporalTypes (Part Atom Bag Fault TypeErrorInfo Global)
open TemporalRelativeReject (Action Method Home Operands Constructed Second)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {a : Action} {strict : Bool} {x : V}

abbrev Tokens := TemporalLex.Tokens

-- A template marker cannot be written as an identifier. Reject
-- interpolation outside the exact loop binding.
def message (scope : Nat) : List Char → Option (Nat × List Char)
  | [] => none
  | '`'::cs => some (scope,cs)
  | '$'::'{'::'r'::'e'::'l'::'a'::'t'::'i'::'v'::'e'::'T'::'o'::'}'::cs =>
      message 1 cs
  | c::cs =>
    if c != '\\' && c != '$' && c.toNat >= 32 && c.toNat < 127 then message scope cs else none

def lexAll (s : String) : JsProof.Result Tokens :=
  match TemporalInvalid.scanWith (message 0) (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "invalid relative argument"


inductive Source where
  | bags (rows : List Bag)
  | loop (rows : List Int)
  deriving Lean.ToExpr

structure Program where
  first : Input
  second : Option Input
  method : Method
  unit : Text
  source : Source
  deriving Lean.ToExpr

def Program.action (p : Program) : Action := ⟨p.method,p.unit,.string⟩

def values (xs : List Int) : List V := xs.map fun n => (Literal.integer n).value

def Source.valid : Source → Bool
  | .bags rows => !rows.isEmpty && rows.all incomplete
  | .loop ns => !ns.isEmpty && decide (ns.length ≤ Arrays.maxLength) &&
      ns.all fun n => (Literal.integer n).safe

def check (p : Program) :=
  TemporalRelativeReject.prepared p.first && pairOK p.method p.second &&
    p.action.checked && p.source.valid

open TemporalLex (take word arrow string Reader endTest)

def declaration : Reader (String × Input) := fun ts => do
  let (id,t) ← word (← take [.word "const"] ts)
  guard (["d","instance","duration","duration1","duration2","oneDay","hours24","hours25"].contains id)
  let (a,t) ← TemporalConstruct.construct (← take [.eq] t)
  return ((id,a),← take [.semi] t)

def prefixOf (first : String) (second : Option String) : Reader (Method × Text) := fun ts => do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] ts
  let t ← arrow t
  if let some other := second then
    let t ← take [.word "Temporal",.dot,.word "Duration",.dot,.word "compare",.lp,
      .word first,.comma,.word other,.comma,.lc,.word "relativeTo"] t
    return ((.compare,[]),t)
  let (op,t) ← word (← take [.word first,.dot] t)
  let (m,k) ← match op with
    | "round" => some (Method.round,"largestUnit")
    | "total" => some (Method.total,"unit")
    | _ => none
  let (u,t) ← string (← take [.lp,.lc,.word k,.colon] t)
  return ((m,u),← take [.comma,.word "relativeTo"] t)

end JsProof.Test262.TemporalRelativeShape

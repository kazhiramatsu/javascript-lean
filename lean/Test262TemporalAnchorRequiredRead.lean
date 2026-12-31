import Test262TemporalAnchorRequiredOptions

/-!
Bind every assertion receiver to the single constructor result. The parser consumes the entire assertion list, distinguishes the two keys and does not discard a second property.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAnchorRequired
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalRelativeReject (Action Method)
open TemporalRelativeCalendar (Scope)
open TemporalRelativeType (point duration Context)
open TemporalRound (Held)
open TemporalPrecision (Pristine Bag Seen)
open AnchorRequired (Form Failure)
open GeneratorMeta (V key ascii)
open Options (Measure)
variable {S : Type} {w t z : World S} {i j fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {strict : Bool} {d : Duration} {x : Text} {q : AnchorRequired.Input}

abbrev Tokens := TemporalLex.Tokens
def lexAll := TemporalLex.lexAll
open TemporalLex (Reader take word string arrow)

structure Program where
  input : TemporalConstruct.Input
  first : Request
  rest : List Request
  deriving Lean.ToExpr

def Program.rows (p : Program) := p.first :: p.rest

def check (p : Program) :=
  (duration p.input).any fun d => p.rows.all (AnchorRequired.reject d)

def argument : Reader Request := fun ts => do
  if let some (s,t) := string ts then return (⟨.low true,s⟩,t)
  let (k,t) ← word (← take [.lc] ts)
  let form ← match k with
    | "largestUnit" => some Form.high
    | "smallestUnit" => some (Form.low false)
    | _ => none
  let (s,t) ← string (← take [.colon] t)
  return (⟨form,s⟩,← take [.rc] t)

def assertion (id : String) : Reader Request := fun ts => do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] ts
  let (q,t) ← argument (← take [.word id,.dot,.word "round",.lp] (← arrow t))
  return (q,← take [.rp,.rp,.semi] t)

def following (id : String) : Nat → Tokens → Option (List Request)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (q,t) ← assertion id ts
    return q :: (← following id fuel t)

def parse (ts : Tokens) : Option Program := do
  let (id,t) ← word (← take [.word "const"] ts)
  guard (id = "d" ∨ id = "d2")
  let (arg,t) ← TemporalConstruct.construct (← take [.eq] t)
  let (first,t) ← assertion id (← take [.semi] t)
  return ⟨arg,first,← following id 64 t⟩

end JsProof.Test262.TemporalAnchorRequired

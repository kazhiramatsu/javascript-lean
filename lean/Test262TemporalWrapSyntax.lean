import Test262TemporalMatrix

/-!
A block holds fresh date bindings. A fixed largest unit uses a string
literal and a literal message. A loop reads its iteration binding both
for property shorthand and for the template substitution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrap
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


open TemporalMove (Operand)
open TemporalConstruct (Literal)
open GeneratorMeta (ascii)

def unitKey := key "largestUnit"
def units := [ascii "years",ascii "months"]

structure Assertion where
  first : Operand Start
  second : Operand Start
  expected : Amount
  unit : Option Text
  message : Text
  deriving Lean.ToExpr

def Assertion.call (x : Assertion) (label : Text) : Call :=
  ⟨x.first,x.second,x.unit.getD label,x.expected⟩

def Assertion.text (x : Assertion) (label : Text) :=
  if x.unit.isSome then x.message else x.message ++ label ++ [41]

structure Block where
  dates : List (Key × Start)
  loop : Bool
  assertions : List Assertion
  deriving Lean.ToExpr

def Block.locals (q : Block) : List Statement :=
  q.dates.map (fun p => .date p.1 p.2)

def header (opt : Bool) : List Statement :=
  if opt then [.calendar,.options] else [.calendar]

inductive Part where
  | intro (reject : Bool)
  | body (block : Block)
  deriving Lean.ToExpr

def collect : List Part → Option (List Block)
  | [] => some []
  | .body x::xs => do return x::(← collect xs)
  | _ => none

def assemble : List Part → Option (Bool × List Block)
  | .intro opt::xs => do
    let bs ← collect xs
    guard (!bs.isEmpty)
    return (opt,bs)
  | _ => none

end JsProof.Test262.TemporalWrap

import Test262TemporalPrecisionRead

/-!
A result identifier is local to its subsequent assertions. All direct
helper calls retain the original operand order. Distinct name sets rule
out aliasing a result, an operand or a harness binding. Fresh inline
operands run in order, each once, with distinct internal names.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrecision
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open GeneratorMeta (V key ascii)
open TemporalRound (Held Created)
open Precision (Fields Settings)
open TemporalLex (Reader take word string arrow endTest)

namespace Read

def helperStart := take [.word "TemporalHelpers",.dot,.word "assertDuration",.lp]

/-- The helper takes ten expected components followed by a description.
A literal zero selects the empty prefix. An extra string literal is
evaluated without effects and has no corresponding parameter. -/
def endDuration (ts : Tokens) : Option Tokens := do
  if let some u := take [.comma,.number 0,.comma] ts then
    let (_,t) ← string u
    return ← take [.rp,.semi] t
  endTest ts

def fields (ts : Tokens) : Option (Expect × Tokens) := do
  let (xs,u) ← TemporalText.Read.many 10 ts
  return (.helper xs,← endDuration u)

def getter (name : String) (ts : Tokens) : Option ((String × Int) × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word name,.dot] ts
  let (k,t) ← word t
  let (.integer z,t) ← TemporalText.Read.expected (← take [.comma] t) | none
  return ((k,z),← endTest t)

def getters (name : String) : Nat → Reader (List (String × Int))
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let some (field,t) := getter name ts | return ([],ts)
    let (tail,u) ← getters name n t
    return (field::tail,u)

def assertion (x : String) (t : Tokens) : Option (Expect × Tokens) := do
  if let some t := helperStart t then
    return ← fields (← take [.word x] t)
  let (xs,u) ← getters x 14 t
  guard (!xs.isEmpty)
  return (.getters xs,u)

def Args.code (args : Args) (e : Expect) : List Instruction :=
  let call := Instruction.compare args.receiver args.operand ⟨args.since,args.bag,e⟩
  let body := match args.inlineSource with
    | none => [call]
    | some value => [.declare args.operand value,call]
  match args.inlineReceiver with
  | none => body
  | some value => .declare args.receiver value :: body

def sequence (seen : List String) : Nat → Tokens → Option (List Instruction)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,ts => do
    if let some t := helperStart ts then
      let (a,t) ← operation t
      let (e,t) ← fields t
      return a.code e ++ (← sequence seen n t)
    let (x,t) ← word (← take [.word "const"] ts)
    guard (!seen.contains x)
    let t ← take [.eq] t
    if instanceName x then
      let (src,t) ← source t
      return .declare x src :: (← sequence (x::seen) n (← take [.semi] t))
    guard (resultName x)
    let (a,t) ← operation t
    let (e,t) ← assertion x (← take [.semi] t)
    return a.code e ++ (← sequence (x::seen) n t)

def direction : List Instruction → Option Bool
  | [] => none
  | .declare .. :: ls => direction ls
  | .compare _ _ q :: _ => some q.since

end Read

def parse (ts : Tokens) : Option Program := do
  let ls ← Read.sequence [] 36 ts
  let .declare _ x :: _ := ls | none
  return ⟨x.family,← Read.direction ls,ls⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified helper strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program} {helper : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check helper p = true) (strict : Bool) : Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalPrecision

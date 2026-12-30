import Test262TemporalRelativeReject
import Test262TemporalZoneBag
import ObjectTemporalAddResult
import ObjectTemporalExactDifference

/-!
Duration.compare, round and total with relativeTo records. The time
zone string can reject partway through reading the nested literal.
Every source string goes through the ISO and time zone recognizers.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeZone
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Action Home Operands Entered ReadMethod)
open TemporalInvalid (Realm Live Caught text)
open TemporalRound (Point Held Created)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalZoneBag (Civil Convert)
open ZoneString (Zone Verdict)
open ISO.Bounds (zoneNS)

def start : Civil := {date := ⟨2000,5,2⟩}
def finish : Civil := {date := ⟨2001,5,2⟩}
def one : Duration := {years := 1}
def twelve : Duration := {months := 12}
def first : Input := ⟨.duration,[.integer 1]⟩
def zero : Input := ⟨.duration,[]⟩
def duration (d : Duration) : Point := ⟨.duration d,0⟩

def action (m : Method) : Action :=
  ⟨m,if m = .compare then [] else ascii "months",.string⟩

theorem admitted (m : Method) : (action m).checked = true := by cases m <;> decide

structure Block where
  array : Bool
  xs : List Text
  raises : Bool
  deriving Lean.ToExpr

inductive Body where
  | named (xs : List Text) (raises : Bool)
  | inline (blocks : List Block)
  deriving Lean.ToExpr

structure Program where
  method : Method
  body : Body
  deriving Lean.ToExpr

def result (bad : Bool) (x : Text) (v : Verdict) :=
  TemporalZoneBag.allowed start x v && match v with
    | .invalid _ => bad
    | .valid q => !bad && validInstant (finish.ns q)

def accepted (bad : Bool) (x : Text) :=
  (ZoneString.parse x).any (result bad x)

def Block.checked (b : Block) :=
  !b.xs.isEmpty && decide (b.xs.length ≤ Arrays.maxLength) && b.xs.all (accepted b.raises)

def check (p : Program) :=
  match p.body with
  | .named xs bad => Block.checked ⟨true,xs,bad⟩
  | .inline bs => !bs.isEmpty && bs.all Block.checked

theorem verdict {bad : Bool} {x : Text} (ok : accepted bad x = true) :
    ∃ v, result bad x v = true := by
  unfold accepted at ok
  cases e : ZoneString.parse x with
  | none => rw [e] at ok; cases ok
  | some v => rw [e] at ok; exact ⟨v,ok⟩

end JsProof.Test262.TemporalRelativeZone

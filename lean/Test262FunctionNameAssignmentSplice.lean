import Test262FunctionNameAssignmentObservation

/-! Every dollar sign must introduce the sole supported substitution.
The lexing boundary is checked on *both* sides of every expression.
Splicing the placeholder back reconstructs the exact template body. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameAssignment
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Checked checked title Created created)

structure Pieces where
  head : Text
  more : List Text
  deriving Lean.ToExpr

def Pieces.expand (p : Pieces) (e : Text) :=
  p.head ++ p.more.foldr (fun t rest => e ++ (t ++ rest)) []

def dropMarker : Text → Option Text
  | 123::101::120::112::114::125::t => some t
  | _ => none

theorem dropped {s t} (ok : dropMarker s = some t) :
    s = [123,101,120,112,114,125] ++ t := by
  unfold dropMarker at ok
  split at ok <;> cases ok
  rfl

def parts : Text → Option Pieces
  | [] => some ⟨[],[]⟩
  | c::s => do
    let p ← parts s
    if c = 36 then
      return ⟨[],(← dropMarker p.head)::p.more⟩
    else return ⟨c::p.head,p.more⟩

theorem restored {s p} (ok : parts s = some p) :
    s = p.expand FunctionNameFor.placeholder := by
  induction s generalizing p with
  | nil => cases ok; rfl
  | cons c cs ih =>
    obtain ⟨q,hit,next⟩ := Assign.bind_some_iff.mp ok
    have prev := ih hit
    split at next
    next eq =>
      cases eq
      obtain ⟨rest,drop,done⟩ := Assign.bind_some_iff.mp next
      cases done
      rw [prev]
      unfold Pieces.expand
      rw [dropped drop]
      rfl
    next =>
      cases next
      exact congrArg (List.cons c) prev

def Spliced (raw code source : Text) :=
  ∃ p, parts raw = some p ∧ raw = p.expand FunctionNameFor.placeholder ∧ source = p.expand code

theorem spliced {raw p} (ok : parts raw = some p) (code : Text) :
    Spliced raw code (p.expand code) := ⟨p,ok,restored ok,rfl⟩

def left : Text → Bool
  | [] => false
  | [x] => x == 32 || x == 9 || x == 10 || x == 40 || x == 91 || x == 61
  | _::t => left t

def right : Text → Bool
  | [] => false
  | x::_ => x == 59 || x == 41 || x == 93

def separated (a : Text) : List Text → Bool
  | [] => true
  | b::t => left a && right b && separated b t

end JsProof.Test262.FunctionNameAssignment

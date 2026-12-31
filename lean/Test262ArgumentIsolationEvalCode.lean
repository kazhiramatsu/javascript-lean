import Test262ArgumentIsolationUse

/-! Direct eval consumes the complete UTF-16 text in a restricted grammar. Empty input, directives, declarations, extra tokens and unrecognized assignments have no derivation. Parsing never consults the assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIsolation
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)

inductive Place where
  | p | code | first
  deriving Lean.ToExpr

def Place.source : Place → String
  | .p => "p"
  | .code => "code"
  | .first => "arguments[0]"

def Place.storeValue : Place → Nat → Statement
  | .p => parameter "p"
  | .code => parameter "code"
  | .first => write

inductive ReadExpr where
  | one
  | arguments
  | code
  deriving Lean.ToExpr

def ReadExpr.source : ReadExpr → String
  | .one => "1"
  | .arguments => "arguments"
  | .code => "code"

def ReadExpr.result (m : Frame) : ReadExpr → Option V
  | .one => some (num 1)
  | .arguments => deref m (.name "arguments")
  | .code => deref m (.name "code")

inductive Code where
  | read (r : ReadExpr)
  | assignment (k : Place) (n : Nat)
  | sequence (k : Place) (n : Nat) (r : ReadExpr)
  deriving Lean.ToExpr

def Code.source : Code → String
  | .read r => r.source
  | .assignment k n => k.source ++ " = " ++ toString n
  | .sequence k n r => k.source ++ " = " ++ toString n ++ "; " ++ r.source

def Code.body : Code → List Statement
  | .read _ => []
  | .assignment k n | .sequence k n _ => [k.storeValue n]

def Code.output (m : Frame) : Code → Option V
  | .read r | .sequence _ _ r => r.result m
  | .assignment _ n => some (num n)

def language : List Code :=
  [.read .one, .read .arguments, .assignment .p 2, .assignment .first 17,
   .sequence .code 17 .arguments, .sequence .first 17 .arguments, .sequence .first 17 .code]

def recognize (input : Text) : List Code → Option Code
  | [] => none
  | c::cs => if input = ascii c.source then some c else recognize input cs

theorem exact_match {input cs c} (ok : recognize input cs = some c) :
    input = ascii c.source ∧ c ∈ cs := by
  induction cs with
  | nil => cases ok
  | cons x xs ih =>
    rw [recognize] at ok
    by_cases eq : input = ascii x.source
    · rw [ite_eq_left eq] at ok
      cases ok
      exact ⟨eq,.head _⟩
    · rw [ite_eq_right eq] at ok
      obtain ⟨spelling,mem⟩ := ih ok
      exact ⟨spelling,.tail _ mem⟩

end JsProof.Test262.ArgumentIsolation

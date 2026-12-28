import Test262WeakConstructRun

/-!
A complete Script whose single include is the pinned isConstructor helper.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakConstruct
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (V Store key str flag num unpack repack guarded)
open WeakLife (Brand Operand proto eval)
open KeyedTable (State verifyRead)
open Weak (Action Frame)
open Constructors (Callable Constructible isConstructor reflectConstructGate HelperReturns)

def run : Program → Option Unit
  | .positive b answer arg => positive b answer arg
  | .negative answer x token => negative answer x token

def Passed : Program → Prop
  | .positive b answer arg => Positive b answer arg
  | .negative answer x token => Negative answer x token

def Program.both (p : Program) := (run p).isSome

theorem check {p : Program} (ok : p.both = true) : Passed p := by
  cases hit : run p with
  | none => rw [Program.both,hit] at ok;cases ok
  | some =>
    cases p with
    | positive => exact positive_sound hit
    | negative => exact negative_sound hit

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,check checked⟩
end JsProof.Test262.WeakConstruct

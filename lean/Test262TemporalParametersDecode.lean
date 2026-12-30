import Test262TemporalParametersData

/-!
Recover mathematical integers from the actual finite binary64
arguments. Retain missing parameters as distinct entries in the list.
No conversion of a fractional or non-finite value is assumed.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalParameters
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalHelpers (Helper)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalNewRequired (Home)
open TemporalRelations (Pending)
open TopLevel (Goal Env)

def finish (neg : Bool) (n : Nat) : Option Literal :=
  if n % 2^1074 = 0 then some (.integer (Increment.whole neg n)) else none

def integral (x : Number) : Option Literal :=
  x.finiteUnits.bind fun p => finish p.1 p.2

theorem finite {x : Number} {n neg} (h : x.finiteUnits = some (neg,n)) :
    integral x = finish neg n := by
  rw [integral,h]
  rfl

def decode : V → Option Literal
  | .primitive (.number x) => integral x
  | .primitive (.text t) => some (.text t)
  | .primitive (.big z) => some (.big z)
  | .primitive .undef => some .missing
  | _ => none

theorem negative : decode (.primitive (.number .negZero)) = some (.integer 0) := by rfl

theorem integer {z : Int} (h : Literal.Exact (.integer z)) :
    integral (.ofInt z) = some (.integer z) := by
  change (Number.ofInt z).finiteUnits = some (decide (z < 0),z.natAbs * 2^1074) at h
  rw [finite h]
  have whole : Increment.whole (decide (z < 0)) (z.natAbs * 2^1074) = z := by
    rw [Increment.whole,Nat.mul_div_cancel _ (by decide : 0 < 2^1074)]
    cases z with
    | ofNat => rfl
    | negSucc n =>
      rw [decide_eq_true (Int.negSucc_lt_zero n)]
      rfl
  rw [finish,Nat.mul_mod_left,whole,ite_eq_left rfl]

theorem decoded {a : Atom} (h : a.input.Exact) : decode a.raw = some a.input := by
  cases a with
  | negZero => exact negative
  | normal x =>
    cases x with
    | integer z => exact integer h
    | big | text | missing => rfl

def convert : List V → Option (List Literal)
  | [] => some []
  | x::xs => do
    let y ← decode x
    return y::(← convert xs)

theorem converted {xs : List Atom} (ok : ∀ a, a ∈ xs.map Atom.input → a.Exact) :
    convert (xs.map Atom.raw) = some (xs.map Atom.input) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have first := decoded (a := x) (ok x.input List.mem_cons_self)
    have rest := ih (fun a t => ok a (List.mem_cons_of_mem _ t))
    rw [List.map_cons,convert,first,rest]
    rfl

end JsProof.Test262.TemporalParameters

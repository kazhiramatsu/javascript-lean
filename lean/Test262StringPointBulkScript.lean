import Test262StringPointBulkCall

/-! A formula in a push loop denotes the same value in every iteration.
Both loop variables are initialized before each use. Each result and
any temporary object become unreachable before the next command. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 3100000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringPointBulk
open Objects
open Values (Text Number Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open PrimitiveHome (key)
open Objects.Compound.Power (Engine Inputs ExactAt)
open Assign (indexKey lengthKey)

inductive Command where
  | arity (n : Nat)
  | name (s : Text)
  | enumerable (b : Bool)
  | direct (args : List Argument) (want : StringCodes.Expected)
  | bulk (body : Formula)
  deriving Repr, Lean.ToExpr

def accepts : Command → Bool
  | .arity n => decide (n = 1)
  | .name s => decide (GeneratorMeta.str method = .primitive (.text s))
  | .enumerable b => !b
  | .direct xs want => direct xs want
  | .bulk x => x.ok

inductive Accepted (engine : Engine) (cap : Nat) : Command → Prop where
  | arity : StringCodes.Selected initial .points initial →
      Names fn "length" (numeric n) → Accepted engine cap (.arity n)
  | name : StringCodes.Selected initial .points initial →
      Names fn "name" (.primitive (.text s)) → Accepted engine cap (.name s)
  | enumerable : Names 34 "String" (.object 35) →
      Names 35 "propertyIsEnumerable" (.object enumId) →
      OwnCheck.Probe.Checked StringCalls.ops.conversion StringCalls.ops.toPrimitive observed
        .propertyIsEnumerable (.object 35) (GeneratorMeta.str method) initial
        (.normal (.primitive (.flag b)),initial) → Accepted engine cap (.enumerable b)
  | direct : Direct xs want → Accepted engine cap (.direct xs want)
  | bulk : Bulk engine cap x → Accepted engine cap (.bulk x)

theorem accepted (ok : accepts c = true) (exact : ExactAt engine 2 15) (room : count ≤ cap) :
    Accepted engine cap c := by
  cases c with
  | arity n => have : n = 1 := of_decide_eq_true ok;subst n;exact .arity installed.1 metadata.1
  | name s =>
    have eq : GeneratorMeta.str method = .primitive (.text s) := of_decide_eq_true ok
    exact .name installed.1 (eq ▸ metadata.2.1)
  | enumerable b =>
    cases b with
    | false => exact .enumerable (get_iff.mpr rfl) metadata.2.2.1 metadata.2.2.2
    | true => cases ok
  | direct => exact .direct (directed ok)
  | bulk => exact .bulk (bulk ok exact room)

def all : List Command → Bool
  | [] => true
  | c :: cs => accepts c && all cs

inductive Executed (engine : Engine) (cap : Nat) : List Command → Prop where
  | done : Executed engine cap []
  | more : Accepted engine cap c → Executed engine cap cs → Executed engine cap (c::cs)

theorem executed (ok : all cs = true) (exact : ExactAt engine 2 15) (room : count ≤ cap) :
    Executed engine cap cs := by
  induction cs with
  | nil => exact .done
  | cons c cs ih =>
    have ⟨yes,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .more (accepted yes exact room) (ih rest)

end JsProof.Test262.StringPointBulk

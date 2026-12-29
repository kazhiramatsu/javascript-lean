import Test262UriUnitsSequence

/-!
The JavaScript less-than loop is indexed by binary64 Numbers. It ranges over the complete dense source array and, in the comparison form, an equally long table. The raw loop stops after 65535 and alone requires the diagnostic helper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriUnits
open JsProof.Values JsProof.Objects
open UriCodec (Mode)
open UriSurrogates (Make make_one decoder encoder indexed array)
open UriLiteral (Call checked checked_iff)
open NumericSpaces (Steps)

inductive Program where
  | raw (m : Mode)
  | same (m : Mode) (name : String) (xs : List Text)
  | compare (m : Mode) (xs ys : List Text) (n : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.helper : Program → Bool
  | .raw _ => true
  | _ => false

def Program.stop : Program → Nat
  | .raw _ => 65536
  | .same _ _ xs => xs.length
  | .compare _ _ _ n => n

def Program.calls : Program → Nat
  | .raw _ => 65535
  | .same _ _ xs => xs.length
  | .compare _ _ _ n => n

def valid (m : Mode) (xs ys : List Text) (n : Nat) :=
  decide (xs ≠ [] ∧ xs.length ≤ Arrays.maxLength ∧ n = xs.length) && check m xs ys

structure Loop (m : Mode) (xs ys : List Text) (n : Nat) (fromTable : Bool) : Prop where
  verified : xs ≠ [] ∧ xs.length ≤ Arrays.maxLength ∧ n = xs.length
  equalSize : xs.length = ys.length
  checks : Checked m xs ys
  sequence : Steps (Item m xs ys fromTable) n 0

theorem valid_iff (target : fromTable = false → ys = xs) :
    valid m xs ys n = true ↔ Loop m xs ys n fromTable := by
  rw [valid,Bool.and_eq_true,decide_eq_true_eq,check_iff]
  refine ⟨?_,fun ok => ⟨ok.verified,ok.checks⟩⟩
  rintro ⟨v,checked⟩
  refine ⟨v,checked.length,checked,?_⟩
  rw [v.2.2]
  exact checked.loop v.2.1 target

def Checks : Program → Prop
  | .raw m => Steps (Raw m) 65536 0
  | .same m _ xs => Loop m xs xs xs.length false
  | .compare m xs ys n => Loop m xs ys n true

def checkProgram : Program → Bool
  | .raw _ => true
  | .same m _ xs => valid m xs xs xs.length
  | .compare m xs ys n => valid m xs ys n

theorem check_program : checkProgram p = true ↔ Checks p := by
  cases p with
  | raw m => exact ⟨fun _ => all_units m,fun _ => rfl⟩
  | same _ _ _ => exact valid_iff (fun _ => rfl)
  | compare _ _ _ _ => exact valid_iff (fun bad => nomatch bad)

def approved (helper : Bool) (p : Program) := decide (p.helper = helper) && checkProgram p

def Runs (helper : Bool) (p : Program) := p.helper = helper ∧ Checks p

theorem approved_iff : approved helper p = true ↔ Runs helper p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq,check_program]
  exact Iff.rfl

theorem raw_excludes_percent (m : Mode) (call : Call (decoder m) [37] (.normal [37])) : False := by
  have bad : Call (decoder m) [37] .uriError :=
    UriSurrogates.decoded (make_one (by decide : 37 < 65536)).valid trivial (.fail .empty)
  cases call.unique bad

end JsProof.Test262.UriUnits

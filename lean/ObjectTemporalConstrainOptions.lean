import ObjectTemporalConstrainCivil
import ObjectTemporalOptionInput
import ObjectAccess

/-!
Projections of GetOptionsObject, GetTemporalOverflowOption and
the two additional reads for interpreting a date in a time zone.
An arrow is an options object. Its parent in this projection is
Function.prototype. Only these three keys are observed.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Constrain
open Rounding (Civil)
open Values (Number Text)

open Options (Field Argument ascii)

inductive Form where
  | omitted | missing | literal | empty | arrow
  deriving Repr, DecidableEq, Lean.ToExpr

def Form.value : Form → Value
  | .omitted | .missing => .undef
  | .literal | .empty | .arrow => .object 2

def Form.resolve : Form → Argument
  | .omitted | .missing => .empty
  | _ => .object 2

def key (k : Field) : Key := .string (ascii k.name)

def Form.object : Form → Object
  | .omitted | .missing => {}
  | .literal => {prototype := some 0, properties := [(key .overflow,.data .undef true true true)]}
  | .empty => {prototype := some 0}
  | .arrow => {prototype := some 1}

def Form.heap (f : Form) : Heap Unit :=
  {nodes := [{},{prototype := some 0},f.object],extra := ()}

theorem accepted (f : Form) : Options.parameter .optional f.value = .normal f.resolve := by
  cases f <;> rfl

def keys (zoned : Bool) : List Field :=
  if zoned then [.disambiguation,.offset,.overflow] else [.overflow]

def observe (f : Form) (call : Calls Unit) : List Field → Option (List Value)
  | [] => some []
  | k::ks => do
    let (.normal v,_) ← Objects.get call f.heap 2 (key k) (.object 2) 3 | none
    return v :: (← observe f call ks)

theorem observed (f : Form) (call : Calls Unit) (zoned : Bool) :
    observe f call (keys zoned) = some ((keys zoned).map (fun _ => Value.undef)) := by
  cases f <;> cases zoned <;> rfl

def overflow (value : Value) : Option Text :=
  match value with
  | .primitive .undef => some (ascii "constrain")
  | .primitive (.text x) =>
    if Options.read false x .overflow = .next then some x else none
  | _ => none

theorem defaults (f : Form) (call : Calls Unit) :
    (observe f call [.overflow]).bind (fun xs => xs.head?.bind overflow) =
      some (ascii "constrain") := by
  rw [show observe f call [.overflow] = some [.undef] from observed f call false]
  rfl

end JsProof.Objects.Temporal.Constrain

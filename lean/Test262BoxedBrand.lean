import Test262SymbolRegistry

/-! ECMA-262 (2025) §§20.3.3.3.1, 21.1.3.7.1 and 22.1.3.35.1.
Unboxing consults the receiver's own internal data slot. Neither an
inherited slot, an ordinary property of the same name nor a user
conversion method can supply this brand. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BoxedBrand
open Objects
open Values (Datum Number Text)

inductive Family where
  | boolean | number | string
  deriving Repr, Lean.ToExpr, DecidableEq

def Family.name : Family → String
  | .boolean => "Boolean"
  | .number => "Number"
  | .string => "String"

def Family.accepts : Family → Datum → Bool
  | .boolean,.flag _ | .number,.number _ | .string,.text _ => true
  | _,_ => false

inductive Method where
  | booleanText | booleanValue | numberValue | stringText | stringValue
  deriving Repr, Lean.ToExpr, DecidableEq

def Method.family : Method → Family
  | .booleanText | .booleanValue => .boolean
  | .numberValue => .number
  | .stringText | .stringValue => .string

def Method.name : Method → String
  | .booleanText | .stringText => "toString"
  | _ => "valueOf"

def Method.result : Method → Datum → Datum
  | .booleanText,.flag b => .text (Assignments.ascii (if b then "true" else "false"))
  | _,d => d

abbrev Slots := List (ObjectId × Datum)

def slot (ss : Slots) (i : ObjectId) : Option Datum :=
  (ss.find? (fun pair => pair.1 == i)).map Prod.snd

def project (ss : Slots) : Objects.Value → Option Datum
  | .primitive v => some v
  | .symbol _ => none
  | .object i => slot ss i

def unbox (family : Family) (ss : Slots) (v : Objects.Value) :=
  (project ss v).filter family.accepts

inductive ThisValue (f : Family) (ss : Slots) : Objects.Value → Datum → Prop where
  | direct : f.accepts d = true → ThisValue f ss (.primitive d) d
  | boxed : slot ss i = some d → f.accepts d = true → ThisValue f ss (.object i) d

theorem unbox_iff : unbox f ss v = some d ↔ ThisValue f ss v d := by
  constructor
  · intro ok
    cases read : project ss v with
    | none => rw [unbox,read] at ok;cases ok
    | some x =>
      rw [unbox,read,Option.filter] at ok
      split at ok
      next keep =>
        cases ok
        cases v with
        | primitive => cases read;exact .direct keep
        | object => exact .boxed read keep
        | symbol => cases read
      next => cases ok
  · intro yes
    cases yes with
    | direct yes => rw [unbox,project,Option.filter,ite_eq_left yes]
    | boxed read yes => rw [unbox,project,read,Option.filter,ite_eq_left yes]

def invoke (m : Method) (ss : Slots) (this : Objects.Value)
    (_args : List Objects.Value) : Objects.Completion Objects.Value :=
  match unbox m.family ss this with
  | none => .typeError
  | some d => .normal (.primitive (m.result d))

theorem branded (valid : ThisValue m.family ss this d) (args : List Objects.Value) :
    invoke m ss this args = .normal (.primitive (m.result d)) := by
  rw [invoke,unbox_iff.mpr valid]

theorem rejected_iff :
    invoke m ss this args = .typeError ↔ ∀ d, ¬ThisValue m.family ss this d := by
  constructor
  · intro fail d valid
    rw [branded valid] at fail;cases fail
  · intro bad
    rw [invoke]
    cases hit : unbox m.family ss this with
    | none => rfl
    | some d => exact False.elim (bad d (unbox_iff.mp hit))

theorem absent (ordinary : slot ss i = none) (m : Method) (args : List Objects.Value) :
    invoke m ss (.object i) args = .typeError := by
  rw [invoke,unbox,project,ordinary];rfl

theorem ignores_arguments (m : Method) (ss : Slots) (v : Objects.Value)
    (xs ys : List Objects.Value) : invoke m ss v xs = invoke m ss v ys := rfl

theorem private_slot (earlier : Slots) (i : ObjectId) (d : Datum) :
    slot ((i,d) :: earlier) i = some d := by
  rw [slot,List.find?_cons,show (i == i) = true from decide_eq_true rfl]
  rfl

theorem string_methods (ss : Slots) (v : Objects.Value) (args : List Objects.Value) :
    invoke .stringText ss v args = invoke .stringValue ss v args := rfl

end JsProof.Test262.BoxedBrand

import JFlowReaders
import JFlowActionDeclare

/-!
Re-use the literal restriction of the existing integer interpreter for
bounded shifts and exponentiation. The other operators accept arbitrary
calculated BigInts, including expressions that modify their inputs.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Effects
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula
open Frames Integers Bindings

variable {A B C D : Type} {m : Module} {s t : World} {keys : List String}
  {rights : Rights} {f : InputsByName} {cs : Contracts} {key : String}
  {a b c e : Flow.Expr} {p : Action B} {q : Action D}
  {emit : A → B} {send : C → D} {xs : Journal.Log} {op : Binary}

open LinkCalls
variable {context : Flow.Decl} {name : String} {es : List Flow.Expr}

abbrev NumericReader (m : Module) (context : Flow.Decl) (rights : Rights) :=
  (e : Flow.Expr) → Option (Numeric m context.params rights e)
abbrev TestReader (m : Module) (context : Flow.Decl) (rights : Rights) :=
  (e : Flow.Expr) → Option (Predicate m context.params rights e)

def namedEffect (table : Table m) (name : String) (args : Arguments m keys rights es) :
    Option (Numeric m keys rights (.call (.ident name) es)) :=
  if shadow : keys.any (fun a => a == name) then none
  else
    match found : Module.resolve m name with
    | none => none
    | some i => do
      let z ← LinkCalls.lookup i table
      if enough : z.val.fn.params.length ≤ es.length then
        some (call (not_shadowed shadow) (found.trans (congrArg some z.property.symm))
          z.val.found z.val.proof args enough)
      else none

def bounded {code : Code} (pair : SourceConversion.Operator op code)
    (left : Numeric m keys rights a) (right : Option (Calculation m keys b)) :
    Option (Numeric m keys rights (.binary op a b)) := do
  let y ← right
  if safe : CallLift.bounded code y then
    return arithmetic pair left (lift y) (CallLift.fits_right safe)
  else none

def applyBinary (op : Binary) (left : Numeric m keys rights a)
    (right : Numeric m keys rights b) (literal : Option (Calculation m keys b)) :
    Option (Numeric m keys rights (.binary op a b)) :=
  match op with
  | .add => some (arithmetic .add left right (fun _ _ _ => rfl))
  | .sub => some (arithmetic .sub left right (fun _ _ _ => rfl))
  | .mul => some (arithmetic .mul left right (fun _ _ _ => rfl))
  | .div => some (arithmetic .div left right (fun _ _ _ => rfl))
  | .rem => some (arithmetic .rem left right (fun _ _ _ => rfl))
  | .exp => bounded .exp left literal
  | .shl => bounded .shl left literal
  | .shr => bounded .shr left literal
  | .ushr => some (arithmetic .ushr left right (fun _ _ _ => rfl))
  | .band => some (arithmetic .band left right (fun _ _ _ => rfl))
  | .bor => some (arithmetic .bor left right (fun _ _ _ => rfl))
  | .bxor => some (arithmetic .bxor left right (fun _ _ _ => rfl))
  | .andOp => some (andThen left right)
  | .orOp => some (orElseValue left right)
  | .coalesce => some (coalesce left right)
  | _ => none

def applyModify (op : Binary) (bound : name ∈ keys)
    (rhs : Numeric m keys rights e) (literal : Option (Calculation m keys e)) :
    Option (Numeric m keys rights (.modify op (.ident name) e)) :=
  if eager : strict op then do
    let combined ← applyBinary op (localRead bound) rhs literal
    return modify bound (strict_eager eager) combined
  else
    match op with
    | .andOp => some (short (choose:=Flow.truth ∘ big) bound (fun _ => rfl) rhs)
    | .orOp => some (short (choose:=fun i => !Flow.truth (big i)) bound (fun _ => rfl) rhs)
    | .coalesce => some (short (choose:=fun _ => false) bound (fun _ => rfl) rhs)
    | _ => none

theorem denied_target (table : Table m) (args : Arguments m keys rights es)
    (shadowed : keys.any (fun x => x == name) = true) :
    namedEffect table name args = none := by
  rw [namedEffect,dite_eq_left shadowed]

end JsProof.JSCert.FlowBridge.Effects

import Test262CallArgumentsExecute

/-!
Readings are calculated independently of expected values. Validation is equivalent to all guards succeeding in every allowed mode. Name metadata certifies the inert definitions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallArguments
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open Objects.Assign (indexKey lengthKey)
open Objects.Arguments (Binding visible size)
open ArgumentScripts (withMethods calleeDescriptor calleeKey)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open Values (Text)
open FunctionReturn (Frame Env enter)

open FunctionResolution (string)

def restoredValues (x : V) (r : Option (Text × Text)) (message : Bool) : List V :=
  match r with
  | some (a,b) => [.undef,string (if message then b else a),x]
  | none => [.undef,x]

def lengthChecks (a b : Nat) : Option Nat → List V
  | some z => [num a,num b,num z]
  | none => [num a,num b]

def Program.actual : Program → List V
  | .localBinding ask .. => if ask then [str "object"] else [flag false]
  | .loop .. => [flag true]
  | .dropped v replacement r _ => restoredValues (num (replacement.getD v)) r false
  | .formalValue n _ => [num n]
  | .localWrite x .. => [string x]
  | .early .. => [str "object"]
  | .twoCalls _ y .. => [str "undefined",string y]
  | .outer .. => [flag false,flag false]
  | .length _ _ _ _ _ _ _ _ zero => lengthChecks 1 5 (zero.map fun _ => 0)
  | .snapshot .. => [str "object",num 0]
  | .whitespace => [.undef,.undef,.undef,.undef]
  | .declaration d => [.object 6,str (Names.name d),num (Names.formal d).length]
  | .parameterEval _ => [flag true,num 1,.object 4]

def Program.required : Program → List V
  | .dropped _ _ r n => restoredValues (num n) r true
  | .formalValue _ n => [num n]
  | .early _ _ _ _ s => [string s]
  | .twoCalls _ _ s y => [string s,string y]
  | .length _ _ _ _ _ _ n m zero => lengthChecks n m zero
  | .snapshot _ s n => [string s,num n]
  | .parameterEval n => [flag true,num n,.object 4]
  | .localBinding true .. => [str "object"]
  | .localBinding false .. => [flag false]
  | .loop .. => [flag true]
  | .localWrite x .. => [string x]
  | .outer .. => [flag false,flag false]
  | .whitespace => [.undef,.undef,.undef,.undef]
  | .declaration d => [.object 6,str (Names.name d),num (Names.formal d).length]

theorem loop_ok (strict all : Bool) (a b x y) :
    loop strict all (Loop.input a b x y) = some [flag true] := by
  cases all
  · obtain ⟨s,run,flag,_⟩ := Loop.first strict a b x y
    unfold loop
    rw [run]
    exact congrArg (fun t => some [GeneratorMeta.flag t]) flag
  · obtain ⟨s,run,flag,_⟩ := Loop.every strict a b x y
    unfold loop
    rw [run]
    exact congrArg (fun t => some [GeneratorMeta.flag t]) flag

theorem restore_ok (strict v replacement r) :
    dropIndex strict v replacement r = some (restoredValues (num (replacement.getD v)) r false) := by
  cases r with
  | none => cases strict <;> cases replacement <;> rfl
  | some pair => cases pair; cases strict <;> cases replacement <;> rfl

theorem check_length (strict three a b c x y zero) :
    lengths strict three a b c x y zero =
      some (lengthChecks 1 5 (zero.map fun _ => 0)) := by
  cases zero <;> exact repack (arguments_length strict three [string a])
    (repack (arguments_length strict three [string b,string c,num x,num y,.object 2]) rfl)

def check (p : Program) := decide (p.actual = p.required)

theorem normalized {p} : check p = true ↔ p.actual = p.required :=
  ⟨of_decide_eq_true,decide_eq_true⟩

theorem runs (strict p) (mode : (Program.mode p).includes strict = true) :
    execute strict p = some p.actual := by
  cases p with
  | localBinding ask _ _ _ _ =>
    cases strict with
    | true => cases mode
    | false => cases ask <;> rfl
  | loop => exact loop_ok ..
  | dropped => exact restore_ok ..
  | length => exact check_length ..
  | parameterEval _ => cases strict; exact Names.live _; cases mode
  | declaration d => cases strict; exact (Names.actual d).1; cases mode
  | whitespace => exact (Names.separates strict).1
  | snapshot func _ _ => cases strict <;> cases func <;> rfl
  | _ => rfl

theorem check_iff {p strict} (mode : (Program.mode p).includes strict = true) :
    check p = true ↔ execute strict p = some p.required := by
  rw [runs strict p mode,Option.some.injEq]
  exact normalized

end JsProof.Test262.CallArguments

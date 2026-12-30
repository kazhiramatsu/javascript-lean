import Test262SmClassArrowRead
import Test262TargetSuperClass
import ObjectPrototypeAPI

/-!
SuperCall explicitly sequences active-function lookup, argument evaluation, capability validation, construction and binding. The default derived path forwards the same argument list directly. Unsupported operations cannot be reported as TypeErrors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperDispatch
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

inductive Form where
  | explicit | implicit
  deriving Lean.ToExpr, DecidableEq

inductive Error where
  | invalid | repeated | raised (id : Nat) | outside

abbrev Reply := SuperCall.Reply State Error
abbrev Receipt := SuperCall.Receipt State Error Nat
abbrev Arguments := State → Reply (List V)

-- Distinguish a known nonconstructor from an object outside the fragment.
structure Plan where
  active : Nat
  classify : Nat → Option Bool
  construct : Build

def lookup (p : Plan) (s : State) : Reply Nat :=
  match s.heap.node p.active with
  | some {prototype:=some i,..} =>
    if (p.classify i).isSome then (.ok i,s) else (.error .outside,s)
  | _ => (.error .outside,s)

def build (p : Plan) (s : State) (fn : Nat) (xs : List V) (n : Nat) : Reply Nat :=
  match p.construct s.heap fn xs n with
  | some (i,h) => (.ok i,{s with heap:=h})
  | none => (.error .outside,s)

def bindThis (s : State) (i : Nat) : Reply Unit :=
  match s.bound with
  | none => (.ok (),{s with bound:=some i})
  | some _ => (.error .repeated,s)

def ops (p : Plan) (args : Arguments) : SuperCall.Ops State Error Nat (List V) Nat where
  lookup := lookup p
  arguments := args
  constructor f := (p.classify f).getD false
  typeError := .invalid
  construct := build p
  bindThis := bindThis
  elements s _ := (.ok (),s)

def supplied (xs : List V) : Arguments := fun s => (.ok xs,s)

-- The implicit derived constructor does not iterate an arguments array
-- and does not execute a source-level super-call binding operation.
def forward (p : Plan) (args : List V) (n : Nat) (s : State) : Receipt :=
  match lookup p s with
  | (.error e,t) => (.stopped .lookup e,t)
  | (.ok f,t) =>
    if (p.classify f).getD false then
      match build p t f args n with
      | (.ok i,u) => (.normal i,u)
      | (.error e,u) => (.stopped .construct e,u)
    else (.stopped .invalid .invalid,t)

inductive Forward (p : Plan) (args : List V) (n : Nat) (s : State) : Receipt → Prop
  | unsupported : lookup p s = (.error e,t) → Forward p args n s (.stopped .lookup e,t)
  | nonCtor : lookup p s = (.ok f,t) → (p.classify f).getD false = false →
    Forward p args n s (.stopped .invalid .invalid,t)
  | failed : lookup p s = (.ok f,t) → (p.classify f).getD false = true →
    build p t f args n = (.error e,u) → Forward p args n s (.stopped .construct e,u)
  | returned : lookup p s = (.ok f,t) → (p.classify f).getD false = true →
    build p t f args n = (.ok i,u) → Forward p args n s (.normal i,u)

theorem forward_iff {p args n s out} : forward p args n s = out ↔ Forward p args n s out := by
  constructor
  · intro h
    cases h
    rw [forward]
    cases eq : lookup p s with
    | mk r t =>
      cases r with
      | error e => exact .unsupported eq
      | ok f =>
        dsimp only
        cases cap : (p.classify f).getD false with
        | false => exact .nonCtor eq cap
        | true =>
          rw [ite_eq_left rfl]
          cases ran : build p t f args n with
          | mk v u =>
            cases v with
            | ok => exact .returned eq cap ran
            | error => exact .failed eq cap ran
  · intro h
    cases h with
    | unsupported hit => rw [forward,hit]
    | nonCtor hit cap => simp only [forward,hit,cap,Bool.false_eq_true,ite_false]
    | failed hit cap ran | returned hit cap ran => simp only [forward,hit,cap,ite_true,ran]

def invoke (p : Plan) (form : Form) (xs : List V) (n : Nat) (s : State) : Receipt :=
  match form with
  | .explicit => SuperCall.run (ops p (supplied xs)) n s
  | .implicit => forward p xs n s

def Invoked (p : Plan) (form : Form) (xs : List V) (n : Nat) (s : State) (out : Receipt) : Prop :=
  match form with
  | .explicit => SuperCall.Evaluates (ops p (supplied xs)) n s out
  | .implicit => Forward p xs n s out

theorem invoke_iff {p form xs n s out} : invoke p form xs n s = out ↔ Invoked p form xs n s out := by
  cases form with
  | explicit => exact SuperCall.run_iff
  | implicit => exact forward_iff

end JsProof.Test262.SmSuperDispatch

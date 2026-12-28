import Test262ChainReceiverSuper
import Test262ChainReceiverReflect

/-!
The first assertion compares receiver identity. The second compares called with the source boolean. Both strictness modes are checked independently, including the ordinary this substitution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainReceiver
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ObjectBox (World State Brand put)
open ChainFlow (Ops run Runs run_iff data call_receiver)
open AssignmentProperty (Layout)

inductive Kind where
  | parent
  | target
  deriving Lean.ToExpr

structure Program where
  kind : Kind
  init : Bool
  written : Bool
  expected : Bool
  deriving Lean.ToExpr

def execute (strict : Bool) (p : Program) :=
  match p.kind with
  | .parent => Parent.client p.init p.written
  | .target => Target.client strict p.init p.written

def Executed (strict : Bool) (p : Program) (h : World) :=
  match p.kind with
  | .parent => Parent.Executed p.init p.written h
  | .target => Target.Executed strict p.init p.written h

theorem execute_iff {strict p t} : execute strict p = some t ↔ Executed strict p t := by
  unfold execute Executed
  cases p.kind with
  | parent => exact Parent.client_iff
  | target => exact Target.client_iff

def comparison : Kind → String
  | .parent => "foo"
  | .target => "newTargetContext"

/-- Both supported contexts contain only primitive undefined, null or
object identities. Strict equality is structural equality on this domain. -/
def observed (p : Program) (h : World) : Bool :=
  match ObjectBox.lookup h (comparison p.kind) with
  | none => false
  | some v =>
    decide (ObjectBox.lookup h "context" = some v) &&
    decide (ObjectBox.lookup h "called" = some (flag p.expected))

def Checked (p : Program) (h : World) : Prop :=
  ∃ v, ObjectBox.lookup h (comparison p.kind) = some v ∧
    ObjectBox.lookup h "context" = some v ∧
    ObjectBox.lookup h "called" = some (flag p.expected)

theorem observed_iff {p h} : observed p h = true ↔ Checked p h := by
  constructor
  · intro ok
    unfold observed at ok
    cases found : ObjectBox.lookup h (comparison p.kind) with
    | none => rw [found] at ok;cases ok
    | some v =>
      rw [found] at ok
      change (_ && _) = true at ok
      rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
      exact ⟨v,found,ok⟩
  · rintro ⟨v,found,a,b⟩
    rw [observed,found]
    change (_ && _) = true
    rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨a,b⟩

def Effects (strict : Bool) (p : Program) :=
  ∃ h, Executed strict p h ∧ Checked p h

def checkFor (strict : Bool) (p : Program) :=
  match execute strict p with
  | some h => observed p h
  | none => false

theorem checkFor_iff {strict p} : checkFor strict p = true ↔ Effects strict p := by
  constructor
  · intro ok
    unfold checkFor at ok
    cases done : execute strict p with
    | none => rw [done] at ok;cases ok
    | some h =>
      rw [done] at ok
      exact ⟨h,execute_iff.mp done,observed_iff.mp ok⟩
  · rintro ⟨h,ok,result⟩
    rw [checkFor,execute_iff.mpr ok]
    exact observed_iff.mpr result

def check (p : Program) := checkFor false p && checkFor true p

theorem check_iff {p} : check p = true ↔ ∀ strict, Effects strict p := by
  rw [check,Bool.and_eq_true,checkFor_iff,checkFor_iff]
  constructor
  · intro casesAll strict
    cases strict
    · exact casesAll.1
    · exact casesAll.2
  · exact fun ok => ⟨ok false,ok true⟩

theorem contexts {strict p t u} (a : Executed strict p t) (b : Executed strict p u) :
    t = u := Option.some.inj ((execute_iff.mpr a).symm.trans (execute_iff.mpr b))

end JsProof.Test262.ChainReceiver

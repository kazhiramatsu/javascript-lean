import Test262AsyncAtomicExpiry
import Test262CompoundNumbers
import Test262Reflexivity

/-!
Follow ordinary and @@toPrimitive receiver calls, actual 32- and 64-bit layouts, conversion, SC reads, result allocation and descriptor access. One source passes Number 1 directly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicPoll
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper requests addAll)
open AsyncAtomicExpiry (expired)
open AtomicWaitGate (Layout)
open AsyncAtomicImmediate (Work Ledger Job unitResult arrayResult)
open Async (Outcome)

open AsyncAtomicExpiry (Arg Invocation Realm Linked prototypes record ops converted)
open AsyncAtomicNotify (allocate allocated Present Exposed)

inductive Kind where
  | single
  | group (big : Bool)
  deriving Repr, Lean.ToExpr, DecidableEq

def Kind.layout : Kind → Layout
  | .single => ⟨false,true,8⟩
  | .group big => ⟨big,true,4⟩

def Kind.first : Kind → Nat
  | .single => 0
  | .group _ => 2

inductive Operand where
  | one
  | cast (a : Arg)

def Kind.inputs : Kind → List Operand
  | .single => [.one]
  | .group _ => [.cast .direct,.cast .ordinary,.cast .exotic]

def Kind.zero (k : Kind) : Scalar :=
  if k.layout.big then .big 0 else .number 0

def Operand.value : Operand → Objects.Value
  | .one => .primitive (.number (.ofNat 1))
  | .cast a => a.input

def Operand.next (h : Realm) : Operand → Realm
  | .one => h
  | .cast a => record h a

theorem delay {h : Realm} (ok : Linked h) (x : Operand) :
    Objects.Strings.toNumber ops h x.value = some (.normal (.ofNat 1),x.next h) := by
  cases x with
  | one => rfl
  | cast a => exact converted ok a

theorem initial (k : Kind) :
    AtomicAccess.access .waitAsync k.layout.target AtomicCell.firstIndex () =
      (.ok ⟨k.layout.fixed.record,0,0⟩,()) ∧
    AtomicCell.integer (fmt k.layout) k.zero = some 0 ∧
    AsyncAtomicDeadline.Finite 1 ∧
    AtomicImmediate.choose (AtomicImmediate.compared k.layout 0)
      (inspected k.layout 0).reply.result (AtomicImmediate.clamp (.ofNat 1)) = none := by
  have admitted : AtomicImmediate.admitted k.layout = true := by
    cases k <;> rfl
  refine ⟨(AtomicImmediate.gate admitted).1,?_,AsyncAtomicDeadline.finite_iff.mp rfl,?_⟩ <;>
    cases k with
    | single => rfl
    | group big => cases big <;> rfl

def loads (k : Kind) := List.replicate k.inputs.length (inspected k.layout 0)

theorem physical (k : Kind) (little : Bool) :
    Serial (fmt k.layout) (area k.layout little) (loads k) zeros zeros ∧
    (inspected k.layout 0).event (fmt k.layout) (area k.layout little) =
      ⟨.seqCst,true,area k.layout little,some 0,none⟩ := by
  have read : (area k.layout little).read zeros = 0 :=
    Objects.DataViews.pack_zero (fun _ => rfl) _ _ _
  refine ⟨?_,rfl⟩
  unfold loads
  induction k.inputs.length with
  | zero => exact .nil
  | succ n ih => exact .cons read ⟨.read,rfl⟩ ih

structure Issued (h : Realm) (x : Operand) (id : Nat) (v : Exposed) (u : Realm) : Prop where
  coercion : Objects.Strings.toNumber ops h x.value = some (.normal (.ofNat 1),x.next h)
  made : allocate prototypes id (x.next h) = (v,u)
  saved : Present prototypes u v
  ticket : v.capability = id
  fresh : h.node v.promise = none
  calls : u.extra = (x.next h).extra

theorem Issued.observe {i : Nat} (ok : Issued h x i v u) (call : Objects.Calls (List Invocation)) :
    Objects.get call u v.result AtomicImmediate.asyncKey (.object v.result) 1 =
      some (.normal (.primitive (.flag true)),u) ∧
    Objects.get call u v.result AtomicImmediate.valueKey (.object v.result) 1 =
      some (.normal (.object v.promise),u) ∧ v.promise ≠ v.result :=
  ⟨(ok.saved.reads call).1,(ok.saved.reads call).2,ok.saved.distinct⟩

theorem issue (h : Realm) (ok : Linked h) (x : Operand) (id : Nat) :
    ∃ v u, Issued h x id v u ∧ Linked u := by
  obtain ⟨saved,same,fresh,_,calls,_⟩ := allocated prototypes id (x.next h)
  refine ⟨_,_,⟨delay ok x,rfl,saved,same,?_,calls⟩,?_⟩
  · cases x <;> exact fresh
  · cases x with
    | cast a => exact AsyncAtomicExpiry.linked ok a id
    | one =>
      have linked := AsyncAtomicExpiry.linked ok .direct id
      rw [record,Arg.calls,List.append_nil] at linked
      exact linked

end JsProof.Test262.AsyncAtomicPoll

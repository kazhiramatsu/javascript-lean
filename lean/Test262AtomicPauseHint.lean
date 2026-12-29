import Test262AtomicAccess
import Test262Constructors
import Test262MethodExtensions

/-!
Draft 2027 §25.4.12. Normal calls return undefined and issue the host-specific hint only on a supporting platform. Constructor probes fail before the hint can be issued.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicPause
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Constructors (Attempt Path Statement Callable Constructible Binds EvaluateNew HelperReturns)
open Values (Datum)

def entry : Properties.Method := ⟨["Atomics"],"pause","pause",0⟩
def memberPath : Path := ⟨"Atomics",["pause"]⟩
def library (root : String) := if root = "Atomics" then MethodExtensions.pause else []

theorem bound : Binds (library "Atomics") memberPath.names entry :=
  Constructors.lookup_iff.mp rfl

theorem callable_only : HelperReturns (.method entry) false ∧ ¬ Constructible (.method entry) :=
  ⟨Constructors.helper_false _,fun constructed => by cases constructed⟩

def attempt : Attempt := ⟨none,.arrow,memberPath,[],none⟩

theorem rejected (now : Number) (start : Nat) :
    EvaluateNew (library "Atomics") now attempt start .typeError start :=
  Constructors.Attempt.run rfl now start

def statements (label : Text) : List Statement :=
  [.probe .sameValue memberPath (some label),.attempt attempt]

theorem completes (label : Text) : Constructors.Completes library (statements label) :=
  (Constructors.completes_iff library _).mp rfl

structure World (S H : Type) where
  state : S
  hardware : H

/-- The optional signaling primitive can update arbitrary hardware state.
Its implementation and elapsed physical time are external to ECMAScript. -/
def invoke (signal : Option (H → H)) (w : World S H) : Datum × World S H :=
  match signal with
  | none => (.undef,w)
  | some f => (.undef,{w with hardware := f w.hardware})

inductive Paused : Option (H → H) → World S H → Datum → World S H → Prop where
  | unsupported : Paused none w .undef w
  | supported : Paused (some f) w .undef {w with hardware := f w.hardware}

theorem invoke_iff : invoke signal w = (value,t) ↔ Paused signal w value t := by
  constructor
  · intro ok
    cases signal with
    | none => cases ok; exact .unsupported
    | some => cases ok; exact .supported
  · intro ok
    cases ok <;> rfl

theorem Paused.unchanged (ok : Paused signal w value t) :
    value = .undef ∧ t.state = w.state := by cases ok <;> exact ⟨rfl,rfl⟩

theorem Paused.unique (first : Paused signal w v t) (second : Paused signal w v' t') :
    v = v' ∧ t = t' := Prod.mk.inj ((invoke_iff.mpr first).symm.trans (invoke_iff.mpr second))

inductive Repeated (signal : Option (H → H)) : Nat → World S H → World S H → Prop where
  | zero : Repeated signal 0 w w
  | succ : Paused signal w .undef t → Repeated signal n t u → Repeated signal (n+1) w u

def signalAfter (signal : Option (H → H)) : Nat → H → H
  | 0,x => x
  | n+1,x => signalAfter signal n ((signal.getD id) x)

theorem repeated_iff : Repeated signal n w t ↔
    t = {w with hardware := signalAfter signal n w.hardware} := by
  constructor
  · intro ok
    induction ok with
    | zero => rfl
    | succ first _ ih => cases first <;> exact ih
  · intro eq
    subst t
    induction n generalizing w with
    | zero => exact .zero
    | succ n ih =>
      cases signal with
      | none => exact .succ .unsupported ih
      | some _ => exact .succ .supported ih

end JsProof.Test262.AtomicPause

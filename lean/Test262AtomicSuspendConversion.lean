import Test262AtomicSuspendQueue

/-!
Read the numeric hint with full ordinary and exotic dispatch on the supplied timeout operand. A non-primitive return from inherited valueOf causes the own toString lookup in the resulting state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicSuspend
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AtomicWaitGate (Layout)

open AtomicAgent (Merge Ordered Together Notice Steps initial Finished)
open AtomicImmediate (Delay clamp Receiver)

open Objects (ObjectId Heap)
open Objects.Conversion (Operations valueOfKey toStringKey)
open Objects.Conversion.Exotic (Converts run_iff)

inductive Atom where
  | zero | stringZero | off | on | nil | negative | minusFive
  deriving Repr, Lean.ToExpr, DecidableEq

def Atom.value : Atom → Datum
  | .zero => .number .posZero
  | .stringZero => .text (ascii "0")
  | .off => .flag false
  | .on => .flag true
  | .nil => .null
  | .negative => .number (.ofInt (-1))
  | .minusFive => .number (.ofInt (-5))

def Atom.delay : Atom → Finite
  | .on => .one
  | _ => .zero

def numeric : Datum → Option Number
  | .number x => some x
  | .flag true => some (.ofNat 1)
  | .flag false | .null => some .posZero
  | .text s => NumericText.toNumber s
  | _ => none

theorem finite (a : Atom) : ∃ n, numeric a.value = some n ∧ clamp n = a.delay.clamped := by
  cases a with
  | stringZero => exact ⟨.posZero,by kernel_rfl,rfl⟩
  | _ => exact ⟨_,rfl,rfl⟩

inductive Method where
  | valueOf | inherited | toString | toPrimitive
  deriving Repr, DecidableEq

abbrev Log := List Method
abbrev Trace := Heap Log

def heap (log : Log) : Trace :=
  { extra := log
    nodes := [
      {properties := [(valueOfKey,.fresh (.object 4))]},
      {prototype := some 0,properties := [(valueOfKey,.fresh (.object 5))]},
      {prototype := some 0,properties := [(toStringKey,.fresh (.object 6))]},
      {prototype := some 0,properties := [(.symbol 1,.fresh (.object 7))]},
      {},{},{},{}] }

def methodId : Receiver → ObjectId
  | .valueOf => 1
  | .toString => 2
  | .toPrimitive => 3

def dispatch : Receiver → Log
  | .valueOf => [.valueOf]
  | .toString => [.inherited,.toString]
  | .toPrimitive => [.toPrimitive]

def note (h : Trace) (m : Method) := { h with extra := h.extra ++ [m] }

/-- Each read models the local object for the selected binding.
Identifiers 4–7 are the inherited and user conversion methods. -/
def operations (a : Atom) : Operations Log where
  get := fun h obj key =>
    Objects.get (fun _ _ _ t => (.typeError,t)) h obj key (.object obj) 3
  callable := fun _ val =>
    match val with
    | .object n => decide (4 ≤ n ∧ n ≤ 7)
    | _ => false
  call := fun h method receiver args =>
    match method,receiver,args with
    | .object 4,.object 2,[] => some (.normal (.object 2),note h .inherited)
    | .object 5,.object 1,[] => some (.normal (.primitive a.value),note h .valueOf)
    | .object 6,.object 2,[] => some (.normal (.primitive a.value),note h .toString)
    | .object 7,.object 3,[arg] =>
        if arg = Objects.Conversion.Exotic.argument (some .number) then
          some (.normal (.primitive a.value),note h .toPrimitive)
        else none
    | _,_,_ => none

theorem method_trace (r : Receiver) (a : Atom) (log : Log) :
    Converts (operations a) 1 (heap log) (some .number) (.object (methodId r))
      (.normal (.primitive a.value),heap (log ++ dispatch r)) := by
  apply run_iff.mp
  cases r with
  | valueOf | toPrimitive => rfl
  | toString =>
    change some (Objects.Completion.normal (Objects.Value.primitive a.value),heap ((log ++ [.inherited]) ++ [.toString])) = _
    rw [List.append_assoc]
    rfl

structure Bindings where
  valueOf : Option Atom := none
  toString : Option Atom := none
  toPrimitive : Option Atom := none
  deriving Repr, Lean.ToExpr, DecidableEq

def Bindings.find (env : Bindings) : Receiver → Option Atom
  | .valueOf => env.valueOf
  | .toString => env.toString
  | .toPrimitive => env.toPrimitive

inductive Arg where
  | literal (a : Atom)
  | name (r : Receiver)
  deriving Repr, Lean.ToExpr, DecidableEq

def convert (env : Bindings) : Arg → Option (Atom × Log)
  | .literal a => some (a,[])
  | .name r => do
    let a ← env.find r
    pure (a,dispatch r)

structure Coerced (env : Bindings) (input : Arg) (a : Atom) (log : Log) : Prop where
  binding : convert env input = some (a,log)
  number : ∃ n, numeric a.value = some n ∧ clamp n = a.delay.clamped
  receiver : ∀ r, input = .name r → env.find r = some a ∧
    ∀ xs, Converts (operations a) 1 (heap xs) (some .number) (.object (methodId r))
      (.normal (.primitive a.value),heap (xs ++ log))

theorem convert_iff : convert env input = some (a,log) ↔ Coerced env input a log := by
  refine ⟨fun binding => ⟨binding,finite a,?_⟩,fun step => step.binding⟩
  intro r eq
  rw [eq,convert] at binding
  obtain ⟨x,ref,binding⟩ := unpack binding
  cases binding
  exact ⟨ref,method_trace _ _⟩

end JsProof.Test262.AtomicSuspend

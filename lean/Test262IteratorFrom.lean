import Test262IteratorFromThrough

/-!
Positive Scripts in the closed Iterator.from fragment. A conversion
whose source assertion expects TypeError must reach that exact
completion. Unsupported operations return none.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFrom
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open IteratorShape (ordinary fromId functionProto)
open Iteration (Record)
open Iteration.Helper (Request)
open Iteration.From (Handle)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source)

set_option exponentiation.threshold 4096

def Program.run : Program → Option Memory
  | .callable g v => callableScript g v
  | .convert xs => each conversion initial xs
  | .compare xs => each comparison initial xs
  | .count c => counted c
  | .throwing => IteratorFrom.throwing
  | .returns expected => IteratorFrom.returns expected
  | .inherits result g => IteratorFrom.inherits result g
  | .forwards g xs => IteratorFrom.forwards g xs
  | .arity next leave => IteratorFrom.arity next leave
  | .through q => IteratorFrom.through q
  | .fallback g tests => each (IteratorFrom.fallback g) initial tests

def Complete (z : Memory) : Program → Prop
  | .callable g v => callableScript g v = some z
  | .convert xs => Executed conversion initial xs z
  | .compare xs => Executed comparison initial xs z
  | .count c => counted c = some z
  | .throwing => throwing = some z
  | .returns expected => returns expected = some z
  | .inherits result g => inherits result g = some z
  | .forwards g xs => forwards g xs = some z
  | .arity next leave => arity next leave = some z
  | .through q => through q = some z
  | .fallback g tests => Executed (fallback g) initial tests z

def Program.accept (helpers : Bool) (p : Program) :=
  decide (p.helper = helpers) && p.run.isSome

def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Passed (helpers : Bool) (p : Program) : Prop :=
  p.helper = helpers ∧ ∃ z, Complete z p

variable {helpers : Bool} {p : Program} {z : Memory}

theorem run_iff : p.run = some z ↔ Complete z p := by
  cases p <;> first | exact each_iff | rfl

theorem Complete.unique {w} (one : Complete z p) (two : Complete w p) : z = w :=
  Option.some.inj ((run_iff.mpr one).symm.trans (run_iff.mpr two))

theorem accept_iff : p.accept helpers = true ↔ Passed helpers p := by
  rw [Program.accept,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨helper,ok⟩
    cases ran : p.run with
    | none => rw [ran] at ok;cases ok
    | some t => exact ⟨helper,t,run_iff.mp ran⟩
  · rintro ⟨helper,t,done⟩
    exact ⟨helper,by rw [run_iff.mpr done];rfl⟩

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept helpers = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,accept_iff.mp checked⟩
end JsProof.Test262.IteratorFrom

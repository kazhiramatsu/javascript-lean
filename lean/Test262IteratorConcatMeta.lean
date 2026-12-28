import Test262IteratorConcatMetaInspect

/-!
Strict and non-strict Script certificates for Iterator.concat metadata
and the prototype inherited by its returned helpers.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatMeta
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)
open IteratorInner (extend mapActions)
open IteratorTrace (bump)
open IteratorBox.Driver (core byRequest property)
open Iteration.Helper (phase)
open IteratorTrace (helperProto)
open IteratorPlan (Binding)
open IteratorFrom (ObjectResult)
open IteratorTrace (reserve)
open IteratorConcat (Session installed begin ask)
open IteratorInner.ValuesPath (atNat beginAt actions)
open IteratorTrace (arrayProto arrayObject valuesFn)
open GeneratorMeta (Probe ascii)
open IteratorConcat (concatId methodKey)
open IteratorShape (functionProto)

def Program.run : Program → Option Memory
  | .metadata field q => IteratorConcatMeta.metadata field q
  | .constructor => IteratorConcatMeta.constructor
  | .typeOf d => IteratorConcatMeta.typeOf d
  | .prototype => IteratorConcatMeta.prototype
  | .instanceOf r => instances r
  | .helpersOf a r b => helpers a r b

def Complete (z : Memory) : Program → Prop
  | .metadata field q => metadata field q = some z
  | .constructor => constructor = some z ∧ ¬ Constructors.Constructible (.method entry)
  | .typeOf d => typeOf d = some z
  | .prototype => prototype = some z ∧
      Lineage.direct initial concatId = some (.normal (.object functionProto),initial)
  | .instanceOf r => instances r = some z
  | .helpersOf a r b => Helpers a r b z

def Program.accept (helpers : Bool) (p : Program) :=
  decide (p.helper = helpers) && p.run.isSome

def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Passed (helpers : Bool) (p : Program) : Prop :=
  p.helper = helpers ∧ ∃ z, Complete z p

variable {helpers : Bool} {p : Program} {z : Memory}

theorem run_iff : p.run = some z ↔ Complete z p := by
  cases p with
  | constructor => exact ⟨fun hit => ⟨hit,method.2.2.2⟩,fun valid => valid.1⟩
  | prototype => exact ⟨fun hit => ⟨hit,method.2.2.1⟩,fun valid => valid.1⟩
  | helpersOf => exact helpers_iff
  | _ => rfl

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
end JsProof.Test262.IteratorConcatMeta

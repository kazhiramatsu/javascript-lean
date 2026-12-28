import Test262IteratorArrayMetaRealm

/-!
Keep propertyHelper.js and isConstructor.js separate. A successful
constructor check must cover both Reflect.construct in the helper
and the direct new expression in the test.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorArrayMeta
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (Probe ascii)
open KeyedTable.Read (Reader take text datum)
open IteratorObjects (iteratorKey nextKey)
open IteratorIndexed (base arrayProto)
open IteratorPlan (staticRead)
open StringScripts (getter proto)
open BoxedBrand (link)


def Program.run : Program → Option Memory
  | .property s q => inspect s q
  | .constructor expected =>
    if expected = Constructors.isConstructor (.method method)
      then some (packed arrayWorld .ctor) else none

def Complete (z : Memory) : Program → Prop
  | .property s q =>
    inspect s q = some z ∧ s.Found ∧ ∃ d, GeneratorMeta.Probed s.realm s.owner s.field q d z
  | .constructor b =>
    z = packed arrayWorld .ctor ∧ Resolved ∧
    Constructors.HelperReturns (.method method) b ∧
    ∀ now n, Constructors.EvaluateNew [method] now attempt n .typeError n

def Program.accept (helpers : Bool) (p : Program) :=
  decide (p.helper = helpers) && p.run.isSome

def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Passed (helpers : Bool) (p : Program) : Prop :=
  p.helper = helpers ∧ ∃ z, Complete z p

variable {helpers : Bool} {p : Program} {z : Memory}

theorem run_iff : p.run = some z ↔ Complete z p := by
  cases p with
  | property s q => exact ⟨fun ok => ⟨ok,inspected ok⟩,fun ok => ok.1⟩
  | constructor b =>
    constructor
    · intro hit
      cases b with
      | false => cases hit;exact ⟨rfl,rejects⟩
      | true => cases hit
    · rintro ⟨rfl,_,got,_⟩
      rw [Constructors.helper_exact got]
      rfl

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
end JsProof.Test262.IteratorArrayMeta

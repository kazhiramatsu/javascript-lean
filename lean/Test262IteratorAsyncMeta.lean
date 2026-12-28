import Test262IteratorAsyncMetaRead

/-!
The proposed descriptor, IsConstructor probe and new-expression
observations all use the same named object in the ES2026 realm.
The TypeError precedes any execution of the method body.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAsyncMeta
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (Probe Helpers World ascii)
open KeyedTable.Read (Reader take text word datum)
open IteratorPlan (staticRead static_get)
open IteratorProps.Read (flags boolean)
open IteratorFrom.Read (close)
open IteratorStream.Read (checkStart)
open Assign (lengthKey)
open IteratorMembers (Field world asyncId Roots roots Reads arrayId)


def start (helper : Helpers) := world true helper

structure Located (helper : Helpers) : Prop where
  installed : Roots (start helper)
  method : Reads (start helper) arrayId (key "fromAsync") (.object asyncId)
  callable : ((start helper).role asyncId).callable = true
  constructible : ((start helper).role asyncId).constructible = false
  name : Reads (start helper) asyncId (key "name") (str "fromAsync")
  length : Reads (start helper) asyncId lengthKey (num 1)

theorem located (helper : Helpers) : Located helper :=
  ⟨roots _ _,get_iff.mpr rfl,rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

def Site.owner : Site → ObjectId
  | .entry => arrayId
  | .metadata _ => asyncId

def Site.field : Site → Key
  | .entry => key "fromAsync"
  | .metadata f => f.field

def inspect (s : Site) (q : Probe) : Option Memory := do
  let (_,t) ← q.run (start .property) s.owner s.field
  return t

theorem inspected {s q z} (ok : inspect s q = some z) :
    Located .property ∧ ∃ d, GeneratorMeta.Probed (start .property) s.owner s.field q d z := by
  obtain ⟨⟨d,_⟩,probe,rest⟩ := unpack ok
  cases rest
  exact ⟨located _,d,GeneratorMeta.probed probe⟩

def method : JsProof.Test262.Properties.Method := ⟨["Array"],"fromAsync","fromAsync",1⟩
def attempt : Constructors.Attempt :=
  ⟨none,.arrow,⟨"Array",["fromAsync"]⟩,[],none⟩

structure Rejected (z : World) : Prop where
  bound : Located .ctor
  probe : Constructors.HelperReturns (.method method) false
  rejects : ∀ now n, Constructors.EvaluateNew [method] now attempt n .typeError n
  final : z = start .ctor

theorem rejects : Rejected (start .ctor) :=
  ⟨located _,Constructors.helper_false _,
    fun now n => Constructors.Attempt.run (a := attempt) (table := [method]) rfl now n,rfl⟩

def Program.run : Program → Option Memory
  | .property s q => inspect s q
  | .constructor => some (start .ctor)

def Complete (z : Memory) : Program → Prop
  | .property s q =>
      inspect s q = some z ∧ Located .property ∧
      ∃ d, GeneratorMeta.Probed (start .property) s.owner s.field q d z
  | .constructor => Rejected z

def Program.accept (helpers : Bool) (p : Program) :=
  decide (p.helper = helpers) && p.run.isSome

def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Passed (helpers : Bool) (p : Program) : Prop :=
  p.helper = helpers ∧ ∃ z, Complete z p

variable {helpers : Bool} {p : Program} {z : Memory}

theorem run_iff : p.run = some z ↔ Complete z p := by
  cases p with
  | property => exact ⟨fun ok => ⟨ok,inspected ok⟩,fun ok => ok.1⟩
  | constructor => exact ⟨fun h => by cases h;exact rejects,fun h => congrArg some h.final.symm⟩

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
end JsProof.Test262.IteratorAsyncMeta

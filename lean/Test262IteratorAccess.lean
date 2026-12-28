import Test262IteratorAccessObserve

/-!
Source-driven access, callback and result observations.
Every success relates validation, getter acquisition, the exact
record passed on, and all before and after checks in order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)
open IteratorTrace (bump localValue setLocal dispatch createHelper)
open IteratorStream (completed complete_ok)

def Program.run (p : Program) : Option Memory := do
  let (r,h) ← initial p.getter p.counters
  guard (checks h p.before)
  let (ctx,v,t) ← invoke r h p.operation
  let u ← bindResult t v p.target.variableName
  let z ← observe ctx u v p.target.useResult
  guard (checks z p.after)
  return z

def Program.accept (helpers : Bool) (p : Program) :=
  decide (p.helper = helpers) && p.run.isSome

def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Completed (p : Program) (z : Memory) : Prop :=
  ∃ r h ctx v t u, initial p.getter p.counters = some (r,h) ∧
    checks h p.before = true ∧ invoke r h p.operation = some (ctx,v,t) ∧
    Invoked r h p.operation ctx v t ∧ bindResult t v p.target.variableName = some u ∧
    observe ctx u v p.target.useResult = some z ∧ checks z p.after = true

def Passed (helpers : Bool) (p : Program) : Prop :=
  p.helper = helpers ∧ ∃ z, Completed p z

variable {helpers : Bool} {p : Program} {z : Memory}

theorem run_iff : p.run = some z ↔ Completed p z := by
  constructor
  · intro ok
    obtain ⟨⟨r,h⟩,ready,rest⟩ := unpack ok
    obtain ⟨_,first,rest⟩ := unpack rest
    obtain ⟨⟨ctx,v,t⟩,hit,rest⟩ := unpack rest
    obtain ⟨u,bound,rest⟩ := unpack rest
    obtain ⟨w,test,rest⟩ := unpack rest
    obtain ⟨_,last,eq⟩ := unpack rest
    cases eq
    exact ⟨r,h,ctx,v,t,u,ready,guarded first,hit,invoked hit,bound,test,guarded last⟩
  · rintro ⟨_,h,_,_,_,_,ready,first,hit,_,bound,test,last⟩
    have a : (guard (checks h p.before) : Option Unit) = some () := by rw [first]; rfl
    have b : (guard (checks z p.after) : Option Unit) = some () := by rw [last]; rfl
    exact repack ready (repack a (repack hit (repack bound (repack test (repack b rfl)))))

theorem Completed.unique {w} (one : Completed p z) (two : Completed p w) : z = w :=
  Option.some.inj ((run_iff.mpr one).symm.trans (run_iff.mpr two))

theorem Completed.all_checks (pass : Completed p z) {a} (member : a ∈ p.after) :
    localValue z a.name = some (.primitive a.value) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,last⟩ := pass
  exact observed last member

theorem accept_iff : p.accept helpers = true ↔ Passed helpers p := by
  rw [Program.accept,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨helper,ok⟩
    cases ran : p.run with
    | none => rw [ran] at ok; cases ok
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
end JsProof.Test262.IteratorAccess

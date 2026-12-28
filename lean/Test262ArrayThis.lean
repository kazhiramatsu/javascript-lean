import Test262ArrayThisObserve

/-!
Each admitted mode checks the complete script. Success exposes
an actual callback dispatch, its bound this value, a successful
body and the final assertion on the resulting heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayThis
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

def Program.run (p : Program) (strict : Bool) : Option Memory := do
  let h ← p.setup
  let tr ← startCall p strict h
  accept p tr

def Complete (p : Program) (strict : Bool) (t : Memory) :=
  ∃ h tr, p.setup = some h ∧ Called p strict h tr ∧ Accepted p tr t

variable {p : Program} {strict : Bool} {t : Memory} {mode : Option Bool}

theorem run_iff : p.run strict = some t ↔ Complete p strict t := by
  constructor
  · intro ok
    obtain ⟨h,start,rest⟩ := unpack ok
    obtain ⟨tr,ran,done⟩ := unpack rest
    exact ⟨h,tr,start,called_iff.mp ran,accepted_iff.mp done⟩
  · rintro ⟨h,tr,start,ran,done⟩
    exact repack start (repack (called_iff.mpr ran) (accepted_iff.mpr done))

theorem Complete.invocation (ok : Complete p strict t) :
    ∃ h tr ev fn prior result,
      p.setup = some h ∧ Called p strict h tr ∧
      tr.events = [ev] ∧ ev.call = some fn ∧
      Bound p strict prior fn result ∧ Accepted p tr t := by
  obtain ⟨h,tr,start,ran,done⟩ := ok
  obtain ⟨ev,fn,only,hit⟩ := done.called
  have mem : ev ∈ tr.events := by rw [only];exact List.Mem.head _
  obtain ⟨prior,result,body⟩ := event_body ran.2.1 mem hit
  exact ⟨_,_,_,_,_,_,start,ran,only,hit,body,done⟩

theorem Complete.unique {u} (a : Complete p strict t) (b : Complete p strict u) : t = u :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def verify (mode : Option Bool) (p : Program) :=
  decide (mode = p.form.mode) && match mode with
  | some s => (p.run s).isSome
  | none => (p.run false).isSome && (p.run true).isSome

def Passed (mode : Option Bool) (p : Program) :=
  mode = p.form.mode ∧ ∀ strict, mode = none ∨ mode = some strict → ∃ t, Complete p strict t

theorem completed : (p.run strict).isSome = true ↔ ∃ t, Complete p strict t := by
  constructor
  · intro ok
    cases run : p.run strict with
    | none => rw [run] at ok;cases ok
    | some t => exact ⟨t,run_iff.mp run⟩
  · rintro ⟨t,ok⟩
    rw [run_iff.mpr ok]
    rfl

theorem verify_iff : verify mode p = true ↔ Passed mode p := by
  unfold verify
  rw [Bool.and_eq_true,decide_eq_true_eq,Passed]
  refine and_congr Iff.rfl ?_
  cases mode with
  | none =>
    change (((p.run false).isSome && (p.run true).isSome) = true) ↔ _
    rw [Bool.and_eq_true,completed,completed]
    constructor
    · rintro ⟨a,b⟩ s _
      cases s
      · exact a
      · exact b
    · intro all
      exact ⟨all false (.inl rfl),all true (.inl rfl)⟩
  | some s =>
    constructor
    · intro ok strict admitted
      rcases admitted with bad | same
      · cases bad
      · cases same;exact completed.mp ok
    · intro all
      exact completed.mpr (all s (.inr rfl))

def Pass (mode : Option Bool) (strict : Bool) (effective : String) : Prop :=
  (mode = none ∨ mode = some strict) ∧
    ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed mode p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify none p = true) (strict : Bool) :
    Pass none strict (script strict src) :=
  ⟨.inl rfl,ts,p,lexedWith lexAll bind comment lex strict,read,verify_iff.mp checked⟩

theorem passOne {src header body : String} {ts : Tokens} {p : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify (some strict) p = true) : Pass (some strict) strict (script strict src) :=
  ⟨.inr rfl,ts,p,lexedWith lexAll bind comment lex strict,read,verify_iff.mp checked⟩
end JsProof.Test262.ArrayThis

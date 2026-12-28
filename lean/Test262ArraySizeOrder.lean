import Test262ArraySizeOrderObserve

/-!
Execute one throwing surface and one Reflect surface in order. The
source and callback identities are reused across the two captures.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySizeOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum word number Reader)
open IteratorCopy.Read (endAssertion endObject)
open Assign (lengthKey)
open Arrays
open Arrays.SetLength (Request Invoked Evaluated Applied)
open Objects.Properties (Fields)
open Assignments (ascii)
open Assign (indexKey)
open Iteration
open ArrayLocked.Read (literal fresh)

def Program.run (p : Program) : Option Memory := do
  let t ← one p.code p.first (initial p.code)
  one p.code p.second t

def verify (helper : Bool) (p : Program) :=
  decide (p.code.helper = helper) && p.run.isSome

def Complete (p : Program) (z : Memory) :=
  ∃ t, PassedOne p.code p.first (initial p.code) t ∧ PassedOne p.code p.second t z

def Passed (helper : Bool) (p : Program) :=
  p.code.helper = helper ∧ ∃ z, Complete p z

variable {p : Program} {z : Memory} {helper : Bool}

theorem run_iff : p.run = some z ↔ Complete p z := by
  constructor
  · intro ok
    obtain ⟨t,first,second⟩ := unpack ok
    exact ⟨t,one_iff.mp first,one_iff.mp second⟩
  · rintro ⟨t,first,second⟩
    exact repack (one_iff.mpr first) (one_iff.mpr second)

theorem Complete.unique {t} (a : Complete p z) (b : Complete p t) : z = t :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem Complete.sequential (done : Complete p z) :
    ∃ h u t, reset p.first (initial p.code) = some h ∧
      Invoked (methods p.code) h.extra.receiver (p.code.request true) h (.typeError,u) ∧
      p.first.check.Valid u ∧ reset p.second u = some t ∧
      u.node t.extra.receiver = none ∧ (∀ i o, u.node i = some o → t.node i = some o) ∧
      Invoked (methods p.code) t.extra.receiver (p.code.request false) t
        (.normal (.primitive (.flag false)),z) ∧ p.second.check.Valid z := by
  obtain ⟨u,⟨⟨h,allocated,_,a⟩,_,left⟩,⟨⟨t,reset',_,b⟩,_,right⟩⟩ := done
  obtain ⟨_,fresh,_,_,_,keep⟩ := reset_fresh reset'
  exact ⟨h,u,t,allocated,a.response true,left,reset',fresh,keep,b.response false,right⟩

theorem verify_iff : verify helper p = true ↔ Passed helper p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨mode,ok⟩
    cases hit : p.run with
    | none => rw [hit] at ok;cases ok
    | some t => exact ⟨mode,t,run_iff.mp hit⟩
  · rintro ⟨mode,z,done⟩
    exact ⟨mode,by rw [run_iff.mpr done];rfl⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helper p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify helper p = true) (strict : Bool) :
    Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,verify_iff.mp checked⟩
end JsProof.Test262.ArraySizeOrder

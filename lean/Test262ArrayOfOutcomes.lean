import Test262ArrayOfObserve

/-!
Exact characterization of a passing observation. A TypeError can
only be attributed to the first CreateDataPropertyOrThrow on a locked
target. A script-thrown object must be the error recorded at the same
operation, with the correct prototype and the same post-state.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOf
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open IteratorBuild.Read (small expected equal instanceOf)
open IteratorCopy.Read (endAssertion endObject define)
open Assign (lengthKey indexKey)
open ArrayOf (Site Ops End)
open Assignment.Closing (Hooks)
open IteratorBuild (plain customInstance constructor inherited)
open IteratorBuild.Id (root arrayProto customProto objectCtor arrayCtor ctor)
open Compound.ArithmeticNumber (sum)


inductive Answer (b : Builder) : Expected → End State → Memory → Prop where
  | success {h : Memory} : h.extra.bad = false → h.extra.raised = none → accepted h b i check = some z →
      Answer b check ⟨.complete,.normal (.object i),h⟩ z
  | rejected {h : Memory} : h.extra.bad = false → h.extra.raised = none → (b = .sealed ∨ b = .fixed) →
      Answer b (.throws .typeError) ⟨.index 0,.typeError,h⟩ h
  | thrown {h : Memory} : h.extra.bad = false → origin b = some site → h.extra.raised = some (site,e) →
      h.node e = some {prototype:=some errorProto} →
      Answer b (.throws .testError) ⟨site,.throwValue (.object e),h⟩ h

variable {z : Memory} {b : Builder} {check : Expected} {out : End State}

theorem answer_iff : responds b check out = some z ↔ Answer b check out z := by
  constructor
  · rintro ok
    obtain ⟨site,status,h⟩ := out
    obtain ⟨_,allowed,ok⟩ := unpack ok
    have safe : (!h.extra.bad) = true := guarded allowed
    rw [Bool.not_eq_true'] at safe
    cases status with
    | normal value =>
      cases value with
      | object i =>
        obtain ⟨_,g,done⟩ := unpack ok
        obtain ⟨phase,none⟩ := Bool.and_eq_true_iff.mp (guarded g)
        cases of_decide_eq_true phase
        exact .success safe (Option.isNone_iff_eq_none.mp none) done
      | _ => cases ok
    | typeError =>
      cases check with
      | throws err =>
        cases err with
        | typeError =>
          obtain ⟨_,g,done⟩ := unpack ok
          obtain ⟨builder,rfl,none⟩ := of_decide_eq_true (guarded g)
          cases done
          exact .rejected safe none builder
        | _ => cases ok
      | _ => cases ok
    | throwValue v =>
      cases v with
      | object e =>
        cases check with
        | throws err =>
          cases err with
          | testError =>
            obtain ⟨_,g,done⟩ := unpack ok
            obtain ⟨phase,raised,proto⟩ := of_decide_eq_true (guarded g)
            cases done
            exact .thrown safe phase raised proto
          | _ => cases ok
        | _ => cases ok
      | _ => cases ok
  · intro ans
    cases ans with
    | success safe clear done =>
      refine repack (x:=()) ?_ (repack (x:=()) ?_ done)
      · rw [safe];rfl
      · rw [clear];rfl
    | rejected safe clear bad =>
      refine repack (x:=()) ?_ (repack (x:=()) ?_ rfl)
      · rw [safe];rfl
      · rw [decide_eq_true ⟨bad,rfl,clear⟩];rfl
    | thrown safe phase raised proto =>
      refine repack (x:=()) ?_ (repack (x:=()) ?_ rfl)
      · rw [safe];rfl
      · rw [decide_eq_true ⟨phase,raised,proto⟩];rfl

theorem Answer.caught {err : IteratorCopy.Error} (ok : Answer b (.throws err) out z) :
    out.heap = z ∧
    ((err = .typeError ∧ out.status = .typeError ∧ out.site = .index 0) ∨
      ∃ e, err = .testError ∧ out.status = .throwValue (.object e) ∧
        origin b = some out.site ∧ z.extra.raised = some (out.site,e)) := by
  cases ok with
  | success _ _ hit => cases hit
  | rejected => exact ⟨rfl,.inl ⟨rfl,rfl,rfl⟩⟩
  | thrown _ phase raised _ => exact ⟨rfl,.inr ⟨_,rfl,rfl,phase,raised⟩⟩
end JsProof.Test262.ArrayOf

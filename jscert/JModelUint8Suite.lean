import JModelImmutableMachine
import Test262Uint8StoreSuite
import FlowSeries

/-!
Each codec call produces an output, including the written prefix of a
failed in-place conversion. Check the corresponding assertion before
appending that output to the caller's history. Duplicates are retained.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Uint8Suite
open Test262 Objects Objects.Uint8Text Test262.Uint8Store
open Flow.Linear (Code effect)
open AsyncMachine (Ends)

abbrev Log := List Output
abbrev Method (A : Type) := A → Code Log Output

variable {A : Type} {op : Method A} {spec : A → Output → Prop}
  {s t : Log} {items : Suite A} {q : Probe A}

def Implements (op : Method A) (spec : A → Output → Prop) :=
  ∀ {x s out t}, Ends (op x) s out t ↔ spec x out ∧ t = s

def record (claim : Claim) (out : Output) : Code Log Unit :=
  .read fun s =>
    if claim.check out then .write (s ++ [out]) (.done ())
    else .blocked "byte observation mismatch"

def step (op : Method A) (q : Probe A) := (op q.input).bind (record q.claim)

theorem record_iff : Ends (record claim out) s () t ↔ Observed claim out ∧ t = s ++ [out] := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,record,effect,← observed_iff]
  cases claim.check out with
  | false => exact ⟨fun h => (nomatch h),fun ⟨h,_⟩ => nomatch h⟩
  | true =>
    change some ((),s ++ [out]) = some ((),t) ↔ _
    rw [Option.some.injEq,Prod.mk.injEq]
    exact ⟨fun h => ⟨rfl,h.2.symm⟩,fun h => ⟨rfl,h.2.symm⟩⟩

theorem step_iff (models : Implements op spec) :
    Ends (step op q) s () t ↔
      ∃ out, spec q.input out ∧ Observed q.claim out ∧ t = s ++ [out] := by
  rw [step,AsyncMachine.bind]
  constructor
  · rintro ⟨v,u,run,stored⟩
    obtain ⟨called,rfl⟩ := models.mp run
    exact ⟨v,called,record_iff.mp stored⟩
  · rintro ⟨v,called,done⟩
    exact ⟨v,s,models.mpr ⟨called,rfl⟩,record_iff.mpr done⟩

def run (op : Method A) := Flow.Series.compile (step op)

theorem suite_iff (models : Implements op spec) :
    (∃ t, Ends (run op items) s () t) ↔ Executed spec items := by
  induction items generalizing s with
  | nil => exact ⟨fun _ => .nil,fun _ => ⟨s,AsyncMachine.relation.mpr .done⟩⟩
  | cons q items ih =>
    obtain ⟨x,c⟩ := q
    constructor
    · rintro ⟨t,steps⟩
      rw [run,Flow.Series.compile,ImmutableMachine.next] at steps
      obtain ⟨mid,first,rest⟩ := steps
      obtain ⟨out,called,checked,_⟩ := (step_iff models).mp first
      exact .cons called checked (ih.mp ⟨t,rest⟩)
    · intro executed
      cases executed with
      | @cons x out c rest head check tail =>
        obtain ⟨t,more⟩ := (ih (s := s ++ [out])).mpr tail
        exact ⟨t,ImmutableMachine.next.mpr
          ⟨_,(step_iff models).mpr ⟨out,head,check,rfl⟩,more⟩⟩

theorem ordered (models : Implements op spec) (done : Ends (run op items) s () t) :
    t.length = s.length + items.length := by
  induction items generalizing s with
  | nil =>
    have same := Flow.Series.empty.mp (AsyncMachine.relation.mp done)
    rw [same]; rfl
  | cons q qs ih =>
    rw [run,Flow.Series.compile,ImmutableMachine.next] at done
    obtain ⟨u,first,more⟩ := done
    obtain ⟨out,_,_,rfl⟩ := (step_iff models).mp first
    rw [ih more,List.length_append,List.length_singleton,List.length_cons,
      Nat.add_assoc,Nat.add_comm 1]

end JsProof.JSCert.Registered.Uint8Suite

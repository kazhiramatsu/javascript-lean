import Test262TypedArrayIndexWorld

/-! Derive the nested constructor and factory visits for every enabled
helper configuration. Indexed observations never call a getter and
have no intervening effects, so the same byte state serves the entire
ordered query list, including repeated reads of a captured descriptor. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayIndex
open Objects TypedArrays
open TypedArrayFamily (Features Factory Visits)

inductive Observed (a : Snapshot) : List Query → Prop where
  | nil : Observed a []
  | next : Answers a q → Observed a rest → Observed a (q :: rest)

theorem observed_iff {qs : List Query} {s : Sample} {k : Element} {f : Factory} {little : Bool}
    {mem : DataViews.Bytes} (ok : Prepared s k f little mem) :
    qs.all (Query.check s) = true ↔ Observed (s.snapshot k f little mem) qs := by
  induction qs with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons q rest ih =>
    rw [List.all_cons,Bool.and_eq_true,answers_iff ok,ih]
    constructor
    · exact fun h => .next h.1 h.2
    · intro yes;cases yes with | next first later => exact ⟨first,later⟩

def Iteration (p : Program) (little : Bool) (f : Factory) (kind : Element) :=
  ∃ mem, Prepared p.sample kind f little mem ∧
    Observed (p.sample.snapshot kind f little mem) p.queries

structure Verified (p : Program) : Prop where
  prototype : ∃ o, Installed p.prototype {} o
  contents : p.sample.check = true
  runs : ∀ (flags : Features) (half little : Bool) (f : Factory), f ∈ p.sample.options flags →
    Visits (Iteration p little f) (p.sample.family.elements half)

theorem first_factory (s : Sample) : .passthrough ∈ s.options ⟨false,false,false⟩ := by
  rw [Sample.options]
  cases s.via <;> exact .head _

theorem verified_iff : check p = true ↔ Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨built,ready⟩,queries⟩
    have site : ∃ o, Installed p.prototype {} o := by
      cases result : startup p.prototype {} with
      | none => rw [result] at built;cases built
      | some o => exact ⟨o,startup_iff.mp result⟩
    refine ⟨site,ready,?_⟩
    intro flags half little f selected
    apply TypedArrayFamily.visits_iff.mpr
    intro k member
    obtain ⟨mem,setup⟩ := prepared ready member selected little
    exact ⟨mem,setup,(observed_iff setup).mp queries⟩
  · intro ok
    obtain ⟨_,done⟩ := ok.prototype
    refine ⟨⟨by rw [startup_iff.mpr done];rfl,ok.contents⟩,?_⟩
    have run := ok.runs ⟨false,false,false⟩ true false .passthrough (first_factory _)
    obtain ⟨_,_,_,setup,trace⟩ := TypedArrayFamily.visits_nonempty run
    exact (observed_iff setup).mpr trace

end JsProof.Test262.TypedArrayIndex

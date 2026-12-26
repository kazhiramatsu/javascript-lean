import Test262ModuleExec

/-!
A negative outcome for a *complete graph*. The head file is the entry
Module. A resolution error requires an accepted entry and failure before
evaluation. A runtime exception requires a successful link and an
evaluation trace with that exact exception. These are disjoint judgements.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Modules

inductive Expected where
  | resolution
  | runtime (reason : Runtime.Error)
  deriving Repr, DecidableEq

inductive Outcome (db : Table) (name : String) : Expected → Prop where
  | resolution : Links db name result → result.failure = true → Outcome db name .resolution
  | runtime : Links db name .ready → schedule db name = some code →
      Executes (importModule db name) code ⟨trace, some e⟩ → Outcome db name (.runtime e)

def checkOutcome (db : Table) (name : String) : Expected → Bool
  | .resolution =>
    match link db name with
    | none => false
    | some status => status.failure
  | .runtime e =>
    match link db name with
    | some .ready =>
      match schedule db name with
      | some ops =>
        match execute (importModule db name) ops with
        | none => false
        | some r => decide (r.error = some e)
      | _ => false
    | _ => false

theorem outcome_sound {db name expected} (h : checkOutcome db name expected = true) :
    Outcome db name expected := by
  cases expected with
  | resolution =>
    rw [checkOutcome] at h
    cases known : link db name with
    | none => rw [known] at h; cases h
    | some s =>
      rw [known] at h
      exact .resolution (link_sound known) h
  | runtime e =>
    cases known : link db name with
    | none => simp [checkOutcome, known] at h
    | some status =>
      cases status with
      | ready =>
        cases program : schedule db name with
        | none => simp [checkOutcome, known, program] at h
        | some ops =>
          cases effect : execute (importModule db name) ops with
          | none => simp [checkOutcome, known, program, effect] at h
          | some r =>
            obtain ⟨trace, exception⟩ := r
            simp [checkOutcome, known, program, effect] at h
            subst exception
            exact .runtime (link_sound known) program (execute_iff.mp effect)
      | _ => simp [checkOutcome, known] at h

theorem Outcome.unique {db name a b} (left : Outcome db name a) (right : Outcome db name b) :
    a = b := by
  cases left with
  | resolution linked failure =>
    cases right with
    | resolution => rfl
    | runtime ready _ _ => exact False.elim (linked.failure_excludes_ready failure ready)
  | runtime linked program eval =>
    cases right with
    | resolution invalid failure => exact False.elim (invalid.failure_excludes_ready failure linked)
    | runtime _ other result =>
      cases Option.some.inj (program.symm.trans other)
      cases eval.unique result
      rfl

def checkGraph (files : List File) (expected : Expected) : Bool :=
  match files with
  | [] => false
  | root :: _ =>
    if fileFormat root.name = some .javascript then
      match table files with
      | some db => checkOutcome db root.name expected
      | none => false
    else false

def Pass (files : List File) (expected : Expected) : Prop :=
  ∃ root rest db, files = root :: rest ∧ fileFormat root.name = some .javascript ∧
    table files = some db ∧ Outcome db root.name expected

theorem sound {files expected} (h : checkGraph files expected = true) : Pass files expected := by
  cases files with
  | nil => cases h
  | cons root rest =>
    rw [checkGraph] at h
    split at h
    · rename_i fmt
      cases assembled : table (root :: rest) with
      | none => rw [assembled] at h; cases h
      | some db =>
        rw [assembled] at h
        exact ⟨root, rest, db, rfl, fmt, assembled, outcome_sound h⟩
    · cases h

theorem Pass.unique {files x y} (a : Pass files x) (b : Pass files y) : x = y := by
  obtain ⟨_, _, _, ha, _, first, one⟩ := a
  obtain ⟨_, _, _, hb, _, second, two⟩ := b
  cases ha
  cases hb
  cases Option.some.inj (first.symm.trans second)
  exact one.unique two

theorem phase_exclusion {files e} (early : Pass files .resolution) :
    ¬Pass files (.runtime e) := fun late => by cases early.unique late

theorem Pass.entry_valid {root rest expected} (h : Pass (root :: rest) expected) :
    ∃ m, classify root = some (.valid m) := by
  obtain ⟨_, _, db, splitFiles, _, built, outcome⟩ := h
  cases splitFiles
  have parsed : ∃ m, fetch db root.name = some m := by
    cases outcome with
    | resolution linked _ | runtime linked _ _ => exact linked.entry_parsed
  obtain ⟨m, found⟩ := parsed
  by_cases yes : distinct ((root :: rest).map File.name) = true
  · rw [table, ite_eq_left yes, assemble] at built
    cases cls : classify root with
    | none => rw [cls] at built; cases built
    | some s =>
      by_cases accepted : admitted s = true
      · cases tail : assemble rest with
        | none => simp only [cls, accepted, ite_true, tail, reduceCtorEq] at built
        | some more =>
          simp only [cls, accepted, ite_true, tail, Option.some.injEq] at built
          subst db
          cases s with
          | valid r => exact ⟨r, rfl⟩
          | invalid site =>
            rw [fetch, findSource, ite_eq_left rfl] at found
            cases found
      · simp only [cls, accepted, ite_false, reduceCtorEq] at built
  · rw [table, ite_eq_right yes] at built
    cases built

end JsProof.Test262.Modules

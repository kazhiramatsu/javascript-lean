import FlowTemporalIncrementLiteral
import FlowTemporalInvalidCompare

/-!
An options record exposes only the prefix up to the invalid rounding
increment. A relative date is checked via its internal slot, while an
omitted value leaves the record empty. The increment is read from the
bag before testing its numeric range.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrementComposition
open Objects Objects.Temporal TemporalIncrement
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalOptions (Clean fieldKey)
open Values (Number Text)
open GeneratorMeta (V key)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff deterministic)
open Flow (Runs)
variable {S A : Type} {sys : Machine S} {w t u h : World S} {r : Realm}
  {i j d : ObjectId} {p : TemporalIncrement.Program} {l : Layout} {f : Options.Field}
  {v : Objects.Value} {x : Number} {s : Text} {e : TemporalIncrement.Expr}
  {strict : Bool} {global : Object} {ids : Ids} {xs ys : List TemporalIncrement.Expr}


open TemporalInvalidComposition (ready ready_iff)

def relative (r : Realm) : V → Code S Unit
  | .primitive .undef => .done ()
  | .object date => ready r .date date
  | _ => .blocked "unexpected relativeTo value"

theorem relative_iff :
    Runs sys (relative r v) w () t ↔ (∃ plain, Relative r w v plain) ∧ w = t := by
  constructor
  · intro run
    cases v with
    | primitive d =>
      cases d <;> cases run
      exact ⟨⟨_, .omitted⟩, rfl⟩
    | symbol => cases run
    | object date =>
      obtain ⟨ok,eq⟩ := ready_iff.mp run
      exact ⟨⟨_, .plainDate ok⟩, eq⟩
  · rintro ⟨⟨_,rel⟩,rfl⟩
    cases rel with
    | omitted => exact .done
    | plainDate ok => exact ready_iff.mpr ⟨ok,rfl⟩

def rejected (x : Number) : Code S Unit :=
  ensure (Increment.read (some x)).isNone

theorem rejected_iff :
    Runs sys (rejected x) w () t ↔ Increment.Evaluates (some x) none ∧ w = t := by
  rw [rejected,ensure_iff,← Increment.read_iff]
  cases Increment.read (some x) <;> simp

def read (r : Realm) (j : ObjectId) (x : Number) : List Options.Field → Code S Unit
  | [] => .blocked "missing roundingIncrement"
  | f :: ks =>
    match f with
    | .largestUnit => seq (TemporalWorld.checkAt 2 j (fieldKey f) .undef) (read r j x ks)
    | .relativeTo => (TemporalWorld.lookup 2 j (fieldKey f)).bind fun value =>
        seq (relative r value) (read r j x ks)
    | .roundingIncrement =>
        match ks with
        | [] => seq (TemporalWorld.checkAt 2 j (fieldKey f) (.primitive (.number x))) (rejected x)
        | _ :: _ => .blocked "no reads after rejection"
    | _ => .blocked "unexpected increment prefix"

theorem read_iff {ks : List Options.Field} :
    Runs sys (read r j x ks) w () t ↔ Reads r w j x ks ∧ w = t := by
  induction ks with
  | nil => exact ⟨(fun bad => by cases bad),fun ⟨bad,_⟩ => by cases bad⟩
  | cons k ks ih =>
    cases k with
    | largestUnit =>
      rw [read,test TemporalWorld.checkAt_iff,ih]
      constructor
      · exact fun ⟨seen,more,eq⟩ => ⟨.largest seen more,eq⟩
      · rintro ⟨got,eq⟩
        cases got with | largest seen more => exact ⟨seen,more,eq⟩
    | relativeTo =>
      rw [read,Runs.bind_iff]
      constructor
      · rintro ⟨value,_,got,run⟩
        obtain ⟨seen,rfl⟩ := TemporalWorld.lookup_iff.mp got
        rw [test relative_iff,ih] at run
        obtain ⟨⟨_,rel⟩,more,eq⟩ := run
        exact ⟨.relativeTo seen rel more,eq⟩
      · rintro ⟨got,eq⟩
        cases got with
        | relativeTo seen rel more =>
          refine ⟨_,_,TemporalWorld.lookup_iff.mpr ⟨seen,rfl⟩,?_⟩
          rw [test relative_iff,ih]
          exact ⟨⟨_,rel⟩,more,eq⟩
    | roundingIncrement =>
      cases ks with
      | cons => exact ⟨(fun bad => by cases bad),fun ⟨bad,_⟩ => by cases bad⟩
      | nil =>
        rw [read,test TemporalWorld.checkAt_iff,rejected_iff]
        constructor
        · exact fun ⟨seen,bad,eq⟩ => ⟨.increment seen bad,eq⟩
        · rintro ⟨got,eq⟩
          cases got with | increment seen bad => exact ⟨seen,bad,eq⟩
    | _ => exact ⟨(fun bad => by cases bad),fun ⟨bad,_⟩ => by cases bad⟩

theorem no_success {ks : List Options.Field} (run : Runs sys (read r j x ks) w () t) (n : Nat) :
    ¬ Increment.Evaluates (some x) (some n) := by
  intro success
  have bad := Increment.read_iff.mpr (read_iff.mp run).1.invalid.2
  rw [Increment.read_iff.mpr success] at bad
  cases bad

end JsProof.Test262.TemporalIncrementComposition

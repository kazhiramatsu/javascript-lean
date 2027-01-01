import FlowTemporalTypesDuration

/-!
Evaluate argument expressions without starting conversion. The pair
case builds two distinct ordinary objects even for equal field lists.
Both exist by the time the first duration is converted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTypesComposition
open Objects Objects.Temporal TemporalWorld TemporalTypes
open TemporalInvalid (Site Realm Ready)
open GeneratorMeta (V key ascii)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u v z : World S}
  {r : TemporalInvalid.Realm} {s : Site} {e : TypeErrorInfo} {strict given : Bool}
  {p : TemporalTypes.Program} {x : V} {i j : ObjectId} {a : Attempt}
  {form : Form} {out : Stage} {args : List V} {xs ys : Bag}

def arguments (r : TemporalInvalid.Realm) : Form → Code S (List V)
  | .none => .done []
  | .text text => .done [.primitive (.text text)]
  | .instanceArg input =>
    (TemporalInvalidComposition.construct r input).bind fun i => .done [.object i]
  | .fields xs => (TemporalFields.build r xs).bind fun i => .done [.object i]
  | .pair xs ys =>
    (TemporalFields.build r xs).bind fun i =>
      (TemporalFields.build r ys).bind fun j => .done [.object i,.object j]

theorem expressed (op : Operands r s w form args u out v) :
    Runs sys (arguments r form) w args u := by
  cases op with
  | bare | utc | iso => exact .done
  | diff _ _ made | fromSlot _ _ made =>
    exact Runs.bind_iff.mpr ⟨_,_,TemporalInvalidComposition.construct_iff.mpr made,.done⟩
  | calendar _ _ _ made | amount _ made =>
    exact Runs.bind_iff.mpr ⟨_,_,TemporalFields.build_iff.mpr made,.done⟩
  | compare _ _ left right =>
    exact Runs.bind_iff.mpr ⟨_,_,TemporalFields.build_iff.mpr left,Runs.bind_iff.mpr
      ⟨_,_,TemporalFields.build_iff.mpr right,.done⟩⟩

theorem allocated_pair (ran : Runs sys (arguments r (.pair xs ys)) w args u) :
    ∃ i j t, args = [.object i,.object j] ∧ Made r w xs i t ∧ Made r t ys j u := by
  obtain ⟨i,t,first,more⟩ := Runs.bind_iff.mp ran
  obtain ⟨j,u,second,last⟩ := Runs.bind_iff.mp more
  cases last
  exact ⟨_,_,_,rfl,TemporalFields.build_iff.mp first,TemporalFields.build_iff.mp second⟩

theorem pair_order (ran : Trace (arguments r (.pair xs ys)) w args u) :
    ∃ i j, args = [.object i,.object j] ∧ i ≠ j ∧ Stored r xs i u ∧ Stored r ys j u := by
  obtain ⟨i,j,t,eq,left,right⟩ := allocated_pair (trace_iff.mp ran)
  have first := (TemporalFields.retained left).2
  obtain ⟨later,last⟩ := TemporalFields.retained right
  refine ⟨_,_,eq,?_,first.preserved later,last⟩
  intro same
  have absent := right.1
  rw [← same,first.1] at absent
  cases absent

theorem no_clock_iff {raw : Values.Text} : impossible raw = true ↔ NoClock raw := by
  refine ⟨noClock,?_⟩
  rintro ⟨h,m,read,none⟩
  rw [impossible,read]
  apply decide_eq_true
  by_cases first : h < 24
  · by_cases second : m < 60
    · have bad := none {hour := h,minute := m} rfl rfl
      have good : Time.valid {hour := h,minute := m} = true :=
        decide_eq_true ⟨first,second,Nat.zero_lt_succ _,
          Nat.zero_lt_succ _,Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩
      rw [bad] at good; cases good
    · exact .inr (Nat.le_of_not_lt second)
  · exact .inl (Nat.le_of_not_lt first)

theorem rejected_iff {raw : Values.Text} : invalid s raw = true ↔ Rejected s raw := by
  refine ⟨rejectText,?_⟩
  rw [invalid,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,no_clock_iff]
  rintro (⟨goal,found,_,blocked,_⟩ | bad)
  · left
    rw [TemporalInvalid.fails,found]
    change ISO.rejects goal raw = true
    rw [ISO.rejects,blocked]
  · exact .inr bad

end JsProof.Test262.TemporalTypesComposition

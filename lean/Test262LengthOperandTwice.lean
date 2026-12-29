import Test262LengthOperandCalls

set_option backward.match.sparseCases false
namespace JsProof.Test262.LengthOperand
open Objects Objects.Arrays
open KeyOperand (World State V ops)

variable {h t : World} {i : ObjectId}

theorem conversion {n}
    (yes : SetLength.Converted numbers (.object i) h (.normal n,t)) :
    h.extra.calls.length < t.extra.calls.length := by
  cases yes with
  | @value v _ _ ex _ =>
    change Conversion.Exotic.FromObject ops 0 h i (some .number) (.normal v,t) at ex
    generalize final : (Objects.Completion.normal v,t) = out at ex
    cases ex with
    | typeError | thrown | invalid => cases final
    | fallback look _ ordinary =>
      cases final
      cases unchanged look
      exact recorded ordinary
    | called _ _ _ call =>
      have bad (u : World) (m : V) : ops.call u m (.object i)
          [Conversion.Exotic.argument (some .number)] = none := by cases m <;> rfl
      rw [bad] at call
      cases call

theorem twice {proto j result} {d : Objects.Properties.Fields}
    (val : d.value = some (.object i))
    (ran : SetLength.Applied numbers proto j d h (.normal result,t)) :
    h.extra.calls.length + 2 ≤ t.extra.calls.length ∧
    ∃ a b first second, SetLength.Converted numbers (.object i) h (.normal first,a) ∧
      SetLength.Converted numbers (.object i) a (.normal second,b) ∧
      h.extra.calls.length < a.extra.calls.length ∧ a.extra.calls.length < b.extra.calls.length ∧
      SetLength.compare first second = true ∧ t.extra.calls = b.extra.calls := by
  obtain ⟨first,a,second,b,_,_,_,newObj,one,two,check,_,_,_,rfl⟩ :=
    (SetLength.normal_iff val).mp ran
  have x := conversion one
  have y := conversion two
  exact ⟨Nat.le_trans (Nat.succ_le_succ x) y,a,b,first,second,one,two,x,y,check,rfl⟩

end JsProof.Test262.LengthOperand

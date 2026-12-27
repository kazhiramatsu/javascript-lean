import ObjectStringConcat
import ObjectStringPadding

/-! Invert every normal method outcome and isolate the RangeError
branch. The two conversions of repeat are performed even when the
receiver is the empty string. Padding can skip its filler conversion. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Build
open Values (Text Number)

variable {S : Type} {ops : Ops S} {h t u : Heap S} {budget : Nat} {s result : Text}
    {events : List Event} {x e : Value} {args : List Value} {m : Method} {index : Offset}

theorem counted_iff :
    (counted budget s index).run ops h = some ⟨.value result,t,events⟩ ↔
      ∃ n, index = .natural n ∧ Fits budget (s.length*n) ∧
        result = copies s n ∧ t = h ∧ events = [] := by
  constructor
  · intro ok
    cases index with
    | natural n =>
      by_cases enough : Fits budget (s.length*n)
      · rw [run_copies _ _ _ enough] at ok
        cases ok
        exact ⟨n,rfl,enough,rfl,rfl,rfl⟩
      · rw [oversized _ _ _ enough] at ok
        cases ok
    | _ => cases ok
  · rintro ⟨_,rfl,enough,rfl,rfl,rfl⟩
    rw [run_copies _ _ _ enough];rfl

theorem receiver_iff :
    m.run budget ops h x args = some ⟨.value result,u,events⟩ ↔
      nullish x = false ∧ ∃ s t rest, toText ops h x = some (.normal s,t) ∧
        (m.after budget args s).run ops t = some ⟨.value result,u,rest⟩ ∧
        events = .text x (.normal s) :: rest := by
  rw [Method.run,Method.recipe]
  split
  next bad =>
    exact ⟨fun hit => (by cases hit),fun yes => False.elim (Bool.noConfusion (bad.symm.trans yes.1))⟩
  next good =>
    exact ⟨fun hit => ⟨Bool.eq_false_iff.mpr good,step_iff.mp hit⟩,fun yes => step_iff.mpr yes.2⟩

theorem times_iff :
    Method.times.run budget ops h x args = some ⟨.value result,u,events⟩ ↔
      nullish x = false ∧ ∃ s t n amount, toText ops h x = some (.normal s,t) ∧
        toNumber ops t (firstArg args) = some (.normal n,u) ∧
        ArraySearch.truncate n = .natural amount ∧ Fits budget (s.length * amount) ∧
        result = copies s amount ∧
        events = [.text x (.normal s),.number (firstArg args) (.normal n)] := by
  rw [receiver_iff]
  constructor
  · rintro ⟨ok,s,t,rest,first,next,rfl⟩
    obtain ⟨n,mid,tail,second,done,rfl⟩ := step_iff.mp next
    obtain ⟨amount,count,fit,rfl,rfl,rfl⟩ := counted_iff.mp done
    exact ⟨ok,s,t,n,amount,first,second,count,fit,rfl,rfl⟩
  · rintro ⟨ok,s,t,n,amount,first,second,count,fit,rfl,rfl⟩
    exact ⟨ok,s,t,_,first,step_iff.mpr
      ⟨n,u,[],second,counted_iff.mpr ⟨amount,count,fit,rfl,rfl,rfl⟩,rfl⟩,rfl⟩

theorem range_after (budget : Nat) (ok : nullish x = false)
    (first : toText ops h x = some (.normal s,t))
    (second : toNumber ops t (firstArg args) = some (.normal n,u))
    (invalid : ∀ k, ArraySearch.truncate n ≠ .natural k) :
    Method.times.run budget ops h x args =
      some ⟨.rangeError,u,[.text x (.normal s),.number (firstArg args) (.normal n)]⟩ := by
  rw [Method.run,Method.recipe,ite_eq_right (Bool.eq_false_iff.mp ok)]
  rw [Recipe.run,Request.invoke,first]
  dsimp only
  rw [Method.after,Recipe.run,Request.invoke,second]
  dsimp only
  rw [(invalid_count _ _ _).mpr invalid]
  rfl

theorem range_step {A : Type} {r : Request A} {k : A → Recipe}
    (ok : (Recipe.ask r k).run ops h = some ⟨.rangeError,u,events⟩) :
    ∃ value next tail, r.invoke ops h = some (.normal value,next) ∧
      (k value).run ops next = some ⟨.rangeError,u,tail⟩ ∧
      events = r.record (.normal value) :: tail := by
  rw [Recipe.run] at ok
  split at ok
  next => cases ok
  next => cases ok
  next => cases ok
  next v t seen =>
    obtain ⟨⟨c,finish,rest⟩,step,same⟩ := Assign.map_some ok
    cases same
    exact ⟨v,t,rest,seen,step,rfl⟩

theorem range_iff :
    Method.times.run budget ops h x args = some ⟨.rangeError,u,events⟩ ↔
      nullish x = false ∧ ∃ s t n, toText ops h x = some (.normal s,t) ∧
        toNumber ops t (firstArg args) = some (.normal n,u) ∧
        (∀ k, ArraySearch.truncate n ≠ .natural k) ∧
        events = [.text x (.normal s),.number (firstArg args) (.normal n)] := by
  constructor
  · intro ok
    rw [Method.run,Method.recipe] at ok
    split at ok
    next => cases ok
    next good =>
      obtain ⟨s,t,rest,first,next,rfl⟩ := range_step ok
      obtain ⟨n,mid,tail,second,done,rfl⟩ := range_step next
      have invalid : ∀ k, ArraySearch.truncate n ≠ .natural k := by
        intro k eq
        rw [eq] at done
        by_cases fits : Fits budget (s.length*k)
        · rw [run_copies _ _ _ fits] at done;cases done
        · rw [oversized _ _ _ fits] at done;cases done
      rw [(invalid_count _ _ _).mpr invalid] at done
      cases done
      exact ⟨Bool.eq_false_iff.mpr good,s,t,n,first,second,invalid,rfl⟩
  · rintro ⟨ok,s,t,n,first,second,invalid,rfl⟩
    exact range_after _ ok first second invalid

theorem normal_text (ok : m.run budget ops h x args = some ⟨.value result,u,events⟩) :
    Text.Representable result := by
  cases m with
  | concat =>
    obtain ⟨_,s,t,rest,step,next,_⟩ := receiver_iff.mp ok
    exact (concat_iff.mp next).representable (Strings.representable step)
  | times =>
    obtain ⟨_,s,t,n,count,first,_,_,fit,rfl,_⟩ := times_iff.mp ok
    exact ⟨copies_valid (Strings.representable first).1 _,
      by rw [copies_length];exact Nat.le_trans fit (Nat.min_le_right ..)⟩
  | padding side =>
    obtain ⟨_,s,t,rest,step,next,_⟩ := receiver_iff.mp ok
    obtain ⟨n,mid,tail,_,done,_⟩ := step_iff.mp next
    exact (padding_iff.mp done).representable (Strings.representable step)
      (ArraySearch.length_bounded _)

theorem receiver_failure (m : Method) (budget : Nat) (args : List Value)
    (ok : nullish x = false) (bad : toText ops h x = some (.throwValue e,t)) :
    m.run budget ops h x args = some ⟨.throwValue e,t,[.text x (.throwValue e)]⟩ := by
  rw [Method.run,Method.recipe,ok]
  exact (Execution.thrown (r:=.text x) (coerce_iff.mp bad)).run

end JsProof.Objects.Strings.Build

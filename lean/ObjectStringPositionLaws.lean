import ObjectStringPosition

/-! Invert successful executions. Every normal result supplies the
ordered conversions, the final heap and the actual UTF-16 answer.
These implications also run in the other direction. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings
open Values (Text Datum Number)

variable {S A : Type} {ops : Ops S} {h final : Heap S} {d : Datum} {es : List Event}

theorem normal_ask_iff {r : Request A} {k : A → Plan} :
    (Plan.ask r k).run ops h = some ⟨.normal d,final,es⟩ ↔
      ∃ x t rest, r.invoke ops h = some (.normal x,t) ∧
        (k x).run ops t = some ⟨.normal d,final,rest⟩ ∧ es = r.record (.normal x) :: rest := by
  constructor
  · rw [Plan.run]
    cases hit : r.invoke ops h with
    | none => intro ok;cases ok
    | some result =>
      obtain ⟨c,t⟩ := result
      intro ok
      cases c with
      | normal x =>
        obtain ⟨⟨b,u,events⟩,next,same⟩ := Assign.map_some ok
        cases same
        exact ⟨x,t,events,rfl,next,rfl⟩
      | _ => cases ok
  · rintro ⟨x,t,rest,step,tail,rfl⟩
    simp only [Plan.run,step,tail,Option.map_some]
    rfl

theorem Position.normal_iff (m : Position) (x : Value) (args : List Value) :
    m.run ops h x args = some ⟨.normal d,final,es⟩ ↔
      nullish x = false ∧ ∃ s t n u rest, toText ops h x = some (.normal s,t) ∧
        toNumber ops t (firstArg args) = some (.normal n,u) ∧
        (m.after args s n).run ops u = some ⟨.normal d,final,rest⟩ ∧
        es = .text x (.normal s) :: .number (firstArg args) (.normal n) :: rest := by
  rw [Position.run,Position.plan]
  split
  next bad =>
    refine ⟨fun ok => (by cases ok),fun yes => ?_⟩
    exact False.elim (Bool.noConfusion (bad.symm.trans yes.1))
  next good =>
    constructor
    · intro ok
      obtain ⟨s,t,more,first,next,rfl⟩ := normal_ask_iff.mp ok
      obtain ⟨n,u,rest,second,done,rfl⟩ := normal_ask_iff.mp next
      exact ⟨Bool.eq_false_iff.mpr good,s,t,n,u,rest,first,second,done,rfl⟩
    · rintro ⟨_,s,t,n,u,rest,first,second,done,rfl⟩
      apply normal_ask_iff.mpr
      exact ⟨s,t,_,first,normal_ask_iff.mpr ⟨n,u,rest,second,done,rfl⟩,rfl⟩

theorem point_iff (m : Point) (x : Value) (args : List Value) :
    (Position.one m).run ops h x args = some ⟨.normal d,final,es⟩ ↔
      nullish x = false ∧ ∃ s t n, toText ops h x = some (.normal s,t) ∧
        toNumber ops t (firstArg args) = some (.normal n,final) ∧
        d = m.answer s (ArraySearch.truncate n) ∧
        es = [.text x (.normal s),.number (firstArg args) (.normal n)] := by
  rw [Position.normal_iff]
  constructor
  · rintro ⟨ok,s,t,n,u,rest,first,second,done,rfl⟩
    cases done
    exact ⟨ok,s,t,n,first,second,rfl,rfl⟩
  · rintro ⟨ok,s,t,n,first,second,rfl,rfl⟩
    exact ⟨ok,s,t,n,final,[],first,second,rfl,rfl⟩

theorem open_span_iff (m : Segment) (x : Value) {args : List Value} (missing : endArg args = none) :
    (Position.span m).run ops h x args = some ⟨.normal d,final,es⟩ ↔
      nullish x = false ∧ ∃ s t n, toText ops h x = some (.normal s,t) ∧
        toNumber ops t (firstArg args) = some (.normal n,final) ∧
        d = .text (m.answer s (ArraySearch.truncate n) none) ∧
        es = [.text x (.normal s),.number (firstArg args) (.normal n)] := by
  rw [Position.normal_iff]
  constructor
  · rintro ⟨ok,s,t,n,u,rest,first,second,done,rfl⟩
    rw [Position.after,missing] at done
    cases done
    exact ⟨ok,s,t,n,first,second,rfl,rfl⟩
  · rintro ⟨ok,s,t,n,first,second,rfl,rfl⟩
    refine ⟨ok,s,t,n,final,[],first,second,?_,rfl⟩
    rw [Position.after,missing];rfl

theorem span_iff (m : Segment) (x : Value) {args : List Value} (present : endArg args = some v) :
    (Position.span m).run ops h x args = some ⟨.normal d,final,es⟩ ↔
      nullish x = false ∧ ∃ s t n u last, toText ops h x = some (.normal s,t) ∧
        toNumber ops t (firstArg args) = some (.normal n,u) ∧ toNumber ops u v = some (.normal last,final) ∧
        d = .text (m.answer s (ArraySearch.truncate n) (some (ArraySearch.truncate last))) ∧
        es = [.text x (.normal s),.number (firstArg args) (.normal n),.number v (.normal last)] := by
  rw [Position.normal_iff]
  constructor
  · rintro ⟨ok,s,t,n,u,rest,first,second,done,rfl⟩
    simp only [Position.after,present] at done
    obtain ⟨last,mid,_,third,finished,rfl⟩ := normal_ask_iff.mp done
    cases finished
    exact ⟨ok,s,t,n,u,last,first,second,third,rfl,rfl⟩
  · rintro ⟨ok,s,t,n,u,last,first,second,third,rfl,rfl⟩
    refine ⟨ok,s,t,n,u,[.number v (.normal last)],first,second,?_,rfl⟩
    simp only [Position.after,present]
    exact normal_ask_iff.mpr ⟨last,final,[],third,rfl,rfl⟩

end JsProof.Objects.Strings

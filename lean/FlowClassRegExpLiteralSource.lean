import FlowClassRegExpContextFile

/-! Expose the spelling used by a parameterized literal parser and the
    origin of its call. Parentheses around the literal do not change the
    connection to the compiled representation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpLiteral.Parser
open Objects.Assign (bind_some_iff)
open TypedArrayBrands (Tokens)

theorem invoked_literal {read : String → Option α} {b xs p md tail}
    (ok : invoke read b xs = some ((p,md),tail)) : ∃ name, read name = some p := by
  rcases xs with _ | ⟨a,t⟩
  · cases ok
  cases a <;> try solve | cases ok
  all_goals
    rcases t with _ | ⟨d,t⟩
    · cases ok
    cases d <;> try solve | cases ok
  all_goals
    rcases t with _ | ⟨c,t⟩
    · cases ok
    cases c <;> try solve | cases ok
  all_goals
    rcases t with _ | ⟨a,t⟩
    · cases ok
    cases a <;> try solve | cases ok
  case' dot =>
    rcases t with _ | ⟨d,t⟩
    · cases ok
    cases d <;> try solve | cases ok
    rcases t with _ | ⟨c,t⟩
    · cases ok
    cases c <;> try solve | cases ok
    rw [invoke.eq_2] at ok
  case' lp => rw [invoke.eq_1] at ok
  all_goals
    obtain ⟨x,source,rest⟩ := bind_some_iff.mp ok
    obtain ⟨⟨_,_⟩,_,rest⟩ := bind_some_iff.mp rest
    obtain ⟨_,_,last⟩ := bind_some_iff.mp rest
    cases last
    exact ⟨_,source⟩

theorem read_literal {readName : String → Option α} {make : α → Call → β} {b xs result}
    (ok : read readName make b xs = some result) :
    ∃ name p call, readName name = some p ∧ result = make p call := by
  rcases xs with _ | ⟨a,t⟩
  · cases ok
  cases a <;> try solve | cases ok
  rename_i what
  by_cases binding : what = "var"
  · subst what
    rcases t with _ | ⟨a,t⟩
    · cases ok
    cases a <;> try solve | cases ok
    rcases t with _ | ⟨a,t⟩
    · cases ok
    cases a <;> try solve | cases ok
    rw [read.eq_1] at ok
    obtain ⟨_,_,rest⟩ := bind_some_iff.mp ok
    obtain ⟨⟨⟨p,m,d⟩,tail⟩,read,rest⟩ := bind_some_iff.mp rest
    obtain ⟨name,source⟩ := invoked_literal read
    obtain ⟨_,_,done⟩ := bind_some_iff.mp rest
    cases done
    exact ⟨name,_,_,source,rfl⟩
  by_cases testing : what = "assert"
  · subst what
    rcases t with _ | ⟨a,t⟩
    · cases ok
    cases a <;> try solve | cases ok
    case dot =>
      rcases t with _ | ⟨a,t⟩
      · cases ok
      cases a <;> try solve | cases ok
      rename_i test
      by_cases eq : test = "sameValue"
      · subst test
        rcases t with _ | ⟨a,t⟩
        · cases ok
        cases a <;> try solve | cases ok
        obtain ⟨⟨⟨p,m,d⟩,tail⟩,read,rest⟩ := bind_some_iff.mp ok
        obtain ⟨name,source⟩ := invoked_literal read
        dsimp only at rest
        rcases fld : field tail with _ | ⟨_,_⟩ <;> rw [fld] at rest
        all_goals
          obtain ⟨_,_,done⟩ := bind_some_iff.mp rest
          cases done
          exact ⟨name,_,_,source,rfl⟩
      rw [read.eq_5] at ok
      · cases ok
      all_goals intros; rename_i h; have ht := (List.cons.inj h).2; cases ht <;> contradiction
    case lp =>
      rcases t with _ | ⟨a,t⟩
      · cases ok
      cases a <;> try solve | cases ok
      all_goals
        obtain ⟨⟨⟨p,m,d⟩,tail⟩,read,rest⟩ := bind_some_iff.mp ok
        obtain ⟨name,source⟩ := invoked_literal read
        obtain ⟨_,_,done⟩ := bind_some_iff.mp rest
        cases done
        exact ⟨name,_,_,source,rfl⟩
  rw [read.eq_5] at ok
  · cases ok
  all_goals intros; rename_i h; cases h; contradiction

theorem parse_literal {readName : String → Option α} {make : α → Call → β} {ts result}
    (ok : parseWith readName make ts = some result) :
    ∃ name p call, readName name = some p ∧ result = make p call := by
  obtain ⟨_,_,rest⟩ := bind_some_iff.mp ok
  obtain ⟨⟨_,_⟩,_,done⟩ := bind_some_iff.mp rest
  exact read_literal done

end JsProof.Test262.RegExpLiteral.Parser

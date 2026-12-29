import Test262GlobalVisibilityRead

/-!
Whole-script evidence retains the dynamically assembled source as well as its inner tokens, the recovered checks and the two distinct script modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalVisibility
open JsProof.Values JsProof.Objects
open JsProof.Objects.ForIn

theorem opened (ok : parse ts = some p) :
    ∃ inner, unwrap ts = some (p.frame,inner) ∧
      collect p.frame inner = some (p.loop,p.tests) := by
  unfold parse at ok
  cases header : unwrap ts with
  | none => rw [header] at ok;cases ok
  | some pair =>
    rcases pair with ⟨frame,t⟩
    rw [header] at ok
    change body frame t = some p at ok
    unfold body at ok
    cases read : collect frame t with
    | none => rw [read] at ok;cases ok
    | some result =>
      rcases result with ⟨loop,tests⟩
      rw [read] at ok
      cases ok
      exact ⟨t,rfl,read⟩

theorem precise_eval (ok : parse ts = some p) (dynamic : p.frame.dynamic = true) :
    ∃ src inner, p.frame = .direct src ∧ evalSource ts = some src ∧
      decode src = some inner ∧ collect (.direct src) inner = some (p.loop,p.tests) := by
  obtain ⟨inner,header,read⟩ := opened ok
  unfold unwrap at header
  split at header
  · cases lex : evalSource ts with
    | none => rw [lex] at header;cases header
    | some src =>
      rw [lex] at header
      dsimp only [Bind.bind,Option.bind] at header
      cases tokens : decode src with
      | none => rw [tokens] at header;cases header
      | some inside =>
        rw [tokens] at header
        have pair : (Frame.direct src,inside) = (p.frame,inner) := Option.some.inj header
        have a := (Prod.mk.inj pair).1
        have b := (Prod.mk.inj pair).2
        rw [← a,← b] at read
        exact ⟨src,inside,a.symm,rfl,tokens,read⟩
  · unfold prefixFrame at header
    split at header
    · cases seen : take [.word "function",.word "test",.lp,.rp,.lc] ts with
      | none => rw [seen] at header;cases header
      | some t =>
        rw [seen] at header
        have pair : (Frame.called,t) = (p.frame,inner) := Option.some.inj header
        rw [← (Prod.mk.inj pair).1] at dynamic
        cases dynamic
    · rw [← (Prod.mk.inj (Option.some.inj header)).1] at dynamic
      cases dynamic

def Pass (dynamic strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs dynamic strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved dynamic p = true) (strict : Bool) :
    Pass dynamic strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass dynamic strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved dynamic p = true := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,approved_iff.mpr run⟩

theorem Pass.evaluated (ok : Pass true strict source) :
    ∃ ts p src inner, LexedWith lex strict source ts ∧ parse ts = some p ∧
      p.frame = .direct src ∧ evalSource ts = some src ∧ decode src = some inner ∧
      collect (.direct src) inner = some (p.loop,p.tests) ∧ Runs true strict p := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  obtain ⟨src,inner,frame,text,tokens,parsed⟩ := precise_eval read run.dynamicCode
  exact ⟨ts,p,src,inner,spell,read,frame,text,tokens,parsed,run⟩

end JsProof.Test262.GlobalVisibility

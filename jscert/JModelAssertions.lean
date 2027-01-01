import JModelPipeline
import Test262Positive

/-! The closed assertion profile is effect free. Each assertion is
checked in order, preserving the caller's complete world on success. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Assertions
open Flow Test262 Test262.Positive
variable {W Q R : Type} {sys : System W Q R} {s t : W} {ss : List Statement}

def verify : List Statement → Plan W Q R Unit
  | [] => .done ()
  | st :: more => if st.check then verify more else .blocked "assertion not justified"

theorem verify_iff :
    Runs sys (verify ss) s () t ↔ Completes ss ∧ s = t := by
  induction ss with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨.done,rfl⟩
    · rintro ⟨_,rfl⟩; exact .done
  | cons a rest ih =>
    rw [verify]
    cases eq : a.check with
    | true =>
      constructor
      · intro h
        obtain ⟨ok,state⟩ := ih.mp h
        exact ⟨.step ((Statement.check_iff a).mp eq) ok,state⟩
      · rintro ⟨proof,state⟩
        cases proof with
        | step _ tail => exact ih.mpr ⟨tail,state⟩
    | false =>
      constructor
      · intro h; cases h
      · rintro ⟨proof,_⟩
        cases proof with
        | step normal _ => rw [(Statement.check_iff a).mpr normal] at eq; contradiction

def nonempty : List Statement → Plan W Q R Unit
  | [] => .blocked "empty assertion program"
  | st::rest => verify (st::rest)

theorem nonempty_iff : Runs sys (nonempty ss) s () t ↔ ss ≠ [] ∧ Completes ss ∧ s = t := by
  cases ss with
  | nil =>
    constructor
    · intro h; cases h
    · exact fun h => False.elim (h.1 rfl)
  | cons _ _ =>
    exact ⟨fun h => ⟨List.cons_ne_nil _ _,verify_iff.mp h⟩, fun h => verify_iff.mpr h.2⟩

theorem positive {strict src} :
    Pass strict src ↔
      ∃ header body, src = script strict (header ++ body) ∧ headerGrammar header = true ∧
        Runs sys ((decode Lex.lexAll Positive.parse body).bind nonempty) s () s := by
  constructor
  · rintro ⟨ts,p,⟨a,b,eq,grammar,lex⟩,read,hit,complete⟩
    exact ⟨a,b,eq,(headerOK_eq a).symm.trans grammar,Runs.bind_iff.mpr
      ⟨p,s,decode_iff.mpr ⟨ts,lex,read,rfl⟩,nonempty_iff.mpr ⟨hit,complete,rfl⟩⟩⟩
  · rintro ⟨a,b,eq,grammar,run⟩
    obtain ⟨p,_,read,evaluate⟩ := Runs.bind_iff.mp run
    obtain ⟨ts,lex,parse,rfl⟩ := decode_iff.mp read
    obtain ⟨hit,complete,_⟩ := nonempty_iff.mp evaluate
    exact ⟨ts,p,⟨a,b,eq,(headerOK_eq a).trans grammar,lex⟩,parse,hit,complete⟩

end JsProof.JSCert.Registered.Assertions

import Test262SwitchScopeRead

/-!
Sloppy eval is certified as a complete inner Script and uses the caller variable environment. Every logged eval carries evidence for the actual interval over which a redeclaration conflict would have been detected. Body statements cannot forge an entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SwitchScope
open Values (Text Datum)
open GeneratorMeta (unpack repack)

def Accurate (s : Store) :=
  ∀ (f : ScopeEval.Interval) (src : Text) (v : Datum), (f,src,v) ∈ s.evals →
    ScopeEval.Performed false f src ⟨⟨"x",some v⟩,.caller⟩

theorem direct_ok {site src s t} (ok : direct site src s = some t) (valid : Accurate s) :
    Accurate t := by
  obtain ⟨v,hit,rfl⟩ := performed ok
  intro f code x member
  rcases List.mem_cons.mp member with eq | old
  · cases eq
    exact hit
  · exact valid f code x old

theorem Expr.accurate {site expr s v t}
    (ok : Expr.eval site expr s = some (v,t)) (valid : Accurate s) : Accurate t := by
  cases expr with
  | literal => cases ok;exact valid
  | save source name last =>
    obtain ⟨u,hit,eq⟩ := unpack ok
    cases eq
    cases source with
    | none => cases hit;exact valid
    | some =>
      have next := direct_ok hit valid
      exact next

theorem selector_ok {site x a s out} (hit : selector site x a s = some out)
    (valid : Accurate s) : Accurate out.2 := by
  obtain ⟨⟨v,t⟩,ev,eq⟩ := unpack hit
  cases eq
  exact Expr.accurate ev valid

theorem selected_ok {site x cs fb s out}
    (hit : CaseBlock.Selected (selector site x) (B := List Stmt) cs fb s out)
    (valid : Accurate s) : Accurate out.2 := by
  induction hit with
  | exhausted => exact valid
  | defer _ ih => exact ih valid
  | thrown h | matched h => exact selector_ok h valid
  | miss h _ ih => exact ih (selector_ok h valid)

theorem sequence_evals {site as v s out}
    (hit : sequence site as v s = some out) : out.2.evals = s.evals := by
  induction as generalizing s v with
  | nil => cases hit;rfl
  | cons a xs ih =>
    obtain ⟨⟨u,t⟩,first,rest⟩ := unpack hit
    refine (ih rest).trans ?_
    cases a with
    | save | varF => cases first;rfl
    | varX => cases site <;> cases first;rfl
    | letX =>
      cases site with
      | lexical =>
        obtain ⟨_,_,eq⟩ := unpack first
        cases eq
        rfl
      | _ => cases first

theorem fall_evals {site cs v s out}
    (hit : CaseBlock.Falls (A := Expr) (body site) cs v s out) :
    out.2.evals = s.evals := by
  induction hit with
  | complete => rfl
  | forward h _ ih => exact ih.trans (sequence_evals h)
  | abrupt h _ =>
    have eq := sequence_evals h
    exact eq

theorem Executed.accurate {b s out} (hit : Executed b s out) (valid : Accurate s) :
    Accurate out.2 := by
  obtain ⟨x,t,site,u,first,entered,runs⟩ := hit
  have before := Expr.accurate first valid
  have opened : Accurate u := by
    unfold Store.openBlock at entered
    split at entered <;> cases entered <;> exact before
  cases runs with
  | failed test => exact selected_ok test opened
  | start test run =>
    have reaching := selected_ok test opened
    unfold Accurate
    rw [fall_evals run]
    exact reaching

theorem Trace.accurate {as v s x t} (hit : Trace as v s x t)
    (valid : Accurate s) : Accurate t := by
  induction hit with
  | done => exact valid
  | step act _ ih =>
    cases act with
    | enter ran => exact ih (ran.accurate valid)
    | compare => exact ih valid

theorem Mode.start_accurate (m : Mode) : Accurate m.start := by
  intro f x v member
  cases m <;> cases member

theorem initial_eval {p : Program} (enabled : enabled p.actions = true)
    (ok : Observed p) :
    ∃ text v name last cs rest,
      p.actions = .enter ⟨false,.save (some text) name last,cs⟩::rest ∧
      ScopeEval.Performed false [] text ⟨⟨"x",some v⟩,.caller⟩ := by
  obtain ⟨s,ran,_⟩ := ok
  have head : ∀ as, SwitchScope.enabled as = true →
      ∃ source name last cs rest,
        as = .enter ⟨false,.save (some source) name last,cs⟩::rest := by
    intro as valid
    cases as with
    | nil => cases valid
    | cons a rest =>
      cases a with
      | compare => cases valid
      | enter b =>
        obtain ⟨lexical,test,cs⟩ := b
        cases lexical with
        | true => cases valid
        | false =>
          cases test with
          | literal => cases valid
          | save source name last =>
            cases source with
            | none => cases valid
            | some source => exact ⟨source,name,last,cs,rest,rfl⟩
  obtain ⟨code,name,last,cs,rest,shape⟩ := head _ enabled
  rw [shape] at ran
  cases ran with
  | step entered _ =>
    cases entered with
    | enter h =>
      obtain ⟨_,_,_,_,first,_⟩ := h
      obtain ⟨v,proof,_⟩ := Expr.eval_before first
      exact ⟨_,v,_,_,_,_,shape,proof⟩

end JsProof.Test262.SwitchScope

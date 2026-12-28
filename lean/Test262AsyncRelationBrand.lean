import Test262AsyncRelationBrandDrain

/-!
A normal Script completion alone cannot establish the two comparisons. Both the success report and complete settlement of every allocated promise are required.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncRelationBrand
open AsyncPrivateCall (Task undef)
open Reactions

def check (p : Program) :=
  (launch p >>= fun w => drain p w sequence).any (fun v => decide (clean p v))

def Effects (p : Program) : Prop :=
  ∃ w js v, launch p = some w ∧ Runs (engine p) w js v ∧ stages js = sequence ∧ clean p v

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  constructor
  · intro yes
    unfold check at yes
    cases complete : (launch p >>= fun w => drain p w sequence) with
    | none => rw [complete] at yes; cases yes
    | some v =>
      rw [complete,Option.any_some] at yes
      obtain ⟨w,begins,done⟩ := AsyncEdge.bind_some complete
      obtain ⟨js,r,seq⟩ := forward done
      exact ⟨w,js,v,begins,r,seq,of_decide_eq_true yes⟩
  · rintro ⟨w,js,v,begins,r,seq,clean⟩
    have done : drain p w sequence = some v := seq ▸ reverse r
    rw [check,begins,Option.bind_eq_bind,Option.bind_some,done,Option.any_some]
    exact decide_eq_true clean

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff p).mpr ok⟩




theorem Pass.behavior {caller src} (ok : Pass caller src) :
    ∃ ts p tail w js v,
      LexedWith lex caller src ts ∧ Read.declaration ts = some tail ∧
      Read.chain tail = some (p,[]) ∧ launch p = some w ∧
      Runs (engine p) w js v ∧ stages js = sequence ∧
      (∀ n, (∃ u, (engine p).run w n = some u) ↔ 7 ≤ n) ∧
      (∃ added, js = w.tasks.queue ++ added ∧ Async.Change w.tasks v.tasks added) ∧
      v.data.checks = [p.firstExpected,p.secondExpected] ∧ v.data.reports = [undef] ∧
      v.tasks.queue = [] ∧ v.tasks.unhandled = [] ∧ v.tasks.fresh = 8 ∧
      (∀ id, id < v.tasks.fresh → ∃ x, v.tasks.lookup id = some (.settled (.fulfilled x))) := by
  obtain ⟨ts,p,lexed,parse,w,js,v,begins,r,seq,valid⟩ := ok
  obtain ⟨tail,decl,chain⟩ := parse_iff.mp parse
  exact ⟨ts,p,tail,w,js,v,lexed,decl,chain,begins,r,seq,budget r seq,fifo r,
    valid.1,valid.2.1,r.empty,valid.2.2.2.1,valid.2.2.1,fulfilled valid⟩

/- A failed first comparison skips the second call, forwarding the original
assertion error. A failed second comparison rejects its own capability. -/


set_option maxHeartbeats 1300000 in
theorem verdict (a b x y : Bool) : check ⟨a,b,x,y⟩ = ((a == x) && (b == y)) := by
  cases a <;> cases b <;> cases x <;> cases y <;> rfl

theorem exact_answers (p : Program) :
    Effects p ↔ p.first = p.firstExpected ∧ p.second = p.secondExpected := by
  obtain ⟨a,b,x,y⟩ := p
  rw [← check_iff,verdict,Bool.and_eq_true]
  change _ ↔ a = x ∧ b = y
  simp only [beq_iff_eq]

def observe (p : Program) (fuel : Nat) : Option (List Bool × List Async.Outcome × List Nat) := do
  let w ← launch p
  let v ← (engine p).run w fuel
  pure (v.data.checks,v.data.reports,v.tasks.unhandled)

set_option maxHeartbeats 1300000 in
theorem failed_first (a b y : Bool) :
    observe ⟨a,b,!a,y⟩ 4 = some ([a],[.rejected (.testError 2)],[]) := by
  cases a <;> cases b <;> cases y <;> rfl

set_option maxHeartbeats 1300000 in
theorem failed_second (a b : Bool) :
    observe ⟨a,b,a,!b⟩ 7 = some ([a,b],[.rejected (.testError 3)],[]) := by
  cases a <;> cases b <;> rfl

end JsProof.Test262.AsyncRelationBrand

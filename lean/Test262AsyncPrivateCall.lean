import Test262AsyncPrivateCallRead
import Test262AsyncPrivateCallResult

/-!
Source-locked proof of private asynchronous operations, including the two constructor clients and their returned nested thenable. A completed script alone is insufficient for success.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPrivateCall
open Values (Text Datum Number)
open Classes.DecimalKeys (splitBind)
open Classes.Elements (lineEnd block)
open Objects (Key ObjectId)
open Classes (Address Store findSlot lookup install)
open Classes.PrivateGenerator (Table dispatch)

def check (p : Program) : Bool :=
  match enter p with
  | none => false
  | some (ctx,s) =>
    match drain p ctx ⟨s,[],false⟩ (sequence p.form) with
    | none => false
    | some q => finished q

def Effects (p : Program) : Prop :=
  ∃ ctx s q, enter p = some (ctx,s) ∧
    Runs p ctx ⟨s,[],false⟩ (sequence p.form) q ∧ finished q = true

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  constructor
  · intro ok
    unfold check at ok
    cases start : enter p with
    | none => rw [start] at ok; cases ok
    | some pair =>
      obtain ⟨ctx,s⟩ := pair
      rw [start] at ok
      dsimp only at ok
      cases run : drain p ctx ⟨s,[],false⟩ (sequence p.form) with
      | none => rw [run] at ok; cases ok
      | some q =>
        rw [run] at ok
        exact ⟨ctx,s,q,start,drain_iff.mp run,ok⟩
  · rintro ⟨ctx,s,q,start,run,final⟩
    simp only [check,start,drain_iff.mpr run]
    exact final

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
    ∃ ts p w ctx s q, LexedWith lex caller src ts ∧ Read.script ts = some (p,[]) ∧
      start p.form.methodBody = some w ∧ Issued p w ctx s ∧
      Runs p ctx ⟨s,[],false⟩ (sequence p.form) q ∧
      (sequence p.form).count .report = 1 ∧ q.reported = true ∧
      q.ledger.queue = [] ∧ q.ledger.unhandled = [] ∧
      ∀ id, id < q.ledger.fresh → ∃ v, q.ledger.lookup id = some (.settled (.fulfilled v)) := by
  obtain ⟨ts,p,tokens,parsed,ctx,s,q,init,steps,ok⟩ := ok
  obtain ⟨w,start,prepared⟩ := entered init
  exact ⟨ts,p,w,ctx,s,q,tokens,parse_iff.mp parsed,start,prepared,steps,
    reports_once p.form,quiescent ok⟩

end JsProof.Test262.AsyncPrivateCall

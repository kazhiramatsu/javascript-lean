import Test262AsyncPrivateCallOrder

/-!
No successful result may leave a pending capability, job, unhandled rejection or outstanding report. The callback passes only on the actual expected operand, with a completed iterator record in the generator variant.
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

def resolved (s : Ledger) : Nat → Bool
  | 0 => true
  | n+1 => match s.lookup n with
    | some (.settled (.fulfilled _)) => resolved s n
    | _ => false

theorem all_resolved {s n} (ok : resolved s n = true) (i : Nat) (hi : i < n) :
    ∃ v, s.lookup i = some (.settled (.fulfilled v)) := by
  induction n with
  | zero => exact nomatch hi
  | succ n ih =>
    rw [resolved] at ok
    split at ok
    next v eq =>
      by_cases last : i = n
      · exact ⟨v,last.symm ▸ eq⟩
      · exact ih ok (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) last)
    next => cases ok

def finished (q : Queue) :=
  q.reported && q.ledger.queue.isEmpty && q.ledger.unhandled.isEmpty &&
    resolved q.ledger q.ledger.fresh

theorem quiescent {q} (ok : finished q = true) :
    q.reported = true ∧ q.ledger.queue = [] ∧ q.ledger.unhandled = [] ∧
      ∀ id, id < q.ledger.fresh → ∃ v, q.ledger.lookup id = some (.settled (.fulfilled v)) := by
  rw [finished,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨yes,jobs⟩,miss⟩,settled⟩ := ok
  refine ⟨yes,?_,?_,all_resolved settled⟩
  · cases eq : q.ledger.queue with
    | nil => rfl
    | cons => rw [eq] at jobs; cases jobs
  · cases eq : q.ledger.unhandled with
    | nil => rfl
    | cons => rw [eq] at miss; cases miss

theorem reports_once (f : Form) : (sequence f).count .report = 1 := by cases f <;> rfl

theorem compared {p ctx q who req target r next}
    (ok : execute p ctx q (.compare who req target) r = some next) :
    extract p.form.generatorBody q req r = some (p.wants who) ∧
      complete q.ledger target undef = some next.ledger := by
  unfold execute at ok
  obtain ⟨d,read,ok⟩ := splitBind ok
  obtain ⟨_,same,ok⟩ := splitBind ok
  obtain ⟨_,out,ok⟩ := splitBind ok
  cases ok
  have eq := (Harness.same_iff _ _).mp (guardTrue same)
  exact ⟨eq ▸ read,out⟩

theorem generator_result {q id r d} (ok : extract true q id r = some d) :
    r = .fulfilled (.object id) ∧ Classes.lookup id q.results = some ⟨d,true⟩ := by
  cases r with
  | rejected => cases ok
  | fulfilled v =>
    cases v with
    | scalar | promise | testError => cases ok
    | object ref =>
      obtain ⟨_,same,ok⟩ := splitBind ok
      have ids : id = ref := Nat.eq_of_beq_eq_true (guardTrue same)
      subst ref
      obtain ⟨⟨x,b⟩,seen,ok⟩ := splitBind ok
      cases b <;> cases ok
      exact ⟨rfl,seen⟩

theorem no_second_report {p ctx q target r} (already : q.reported = true) :
    execute p ctx q (.report target) r = none := by
  cases r with
  | rejected => rfl
  | fulfilled v =>
    cases v with
    | object | promise | testError => rfl
    | scalar d =>
      cases d with
      | undef => simp only [execute,already]; rfl
      | _ => rfl

theorem return_adopted {p ctx q target next}
    (ok : runOutside p ctx q target = some next) :
    readRef ctx.world ctx.c = some ctx.fn ∧
    ∃ inner s, issue p .outside q.ledger = some (inner,s) ∧ inner ≠ target ∧
      next.ledger.queue = s.queue ++ [(.assimilate target,.fulfilled (.promise inner))] := by
  obtain ⟨f,look,ok⟩ := splitBind ok
  obtain ⟨_,hit,ok⟩ := splitBind ok
  obtain ⟨⟨id,s⟩,ran,ok⟩ := splitBind ok
  obtain ⟨_,fresh,ok⟩ := splitBind ok
  cases ok
  exact ⟨(guardTrue hit).symm ▸ look,id,s,ran,guardTrue fresh,rfl⟩

end JsProof.Test262.AsyncPrivateCall

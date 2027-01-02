import JModelNumeralRuntime
import FlowSeries

/-!
After a static syntax check, resolve the left operand. Even a continuation
that would mutate every binding cannot run when the name is absent. A
comparison reads two converted numbers with the chosen equality semantics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.NumeralRuntime
open Test262 Numeral Values Flow.Linear
open AsyncMachine (Ends)
abbrev Right := Runtime.Datum → Code Runtime.State Runtime.Outcome
variable {strict : Bool} {stmt : Statement} {p : Numeral.Program}
  {t : Runtime.State} {src : String}

def caught (out : Runtime.Outcome) : Code Runtime.State Unit :=
  match out.error with
  | some .reference => .done ()
  | _ => .blocked "expected a ReferenceError"

def statement (strict : Bool) (next : Right) : Statement → Code Runtime.State Unit
  | .compare k lhs rhs =>
    fetch (lhs.eval strict) fun a => fetch (rhs.eval strict) fun b =>
      insist (k.accepts a b) (.done ())
  | .unbound x op arg =>
    insist (!Realm.scriptNames.contains x && validRight strict op arg)
      ((readThen x next).bind caught)

theorem statement_iff (next : Right) :
    Ends (statement strict next stmt) {} () t ↔ Completed strict stmt ∧ t = {} := by
  rw [← completed_iff,AsyncMachine.relation,runs_iff]
  cases stmt with
  | compare k lhs rhs =>
    rw [statement,Statement.check,Numeral.compare]
    cases lhs.eval strict with
    | none => constructor <;> intro h <;> first | cases h.1 | cases h
    | some a =>
      cases rhs.eval strict with
      | none => constructor <;> intro h <;> first | cases h.1 | cases h
      | some b =>
        change effect (insist (k.accepts a b) (.done ())) {} = some ((),t) ↔
          k.accepts a b = true ∧ t = {}
        cases k.accepts a b with
        | false => constructor <;> intro h <;> first | cases h.1 | cases h
        | true =>
          constructor
          · intro h; cases h; exact ⟨rfl,rfl⟩
          · rintro ⟨_,rfl⟩; rfl
  | unbound x op arg =>
    rw [statement,Statement.check,← runs_iff,← AsyncMachine.relation,AsyncMachine.checked]
    apply and_congr_right
    intro _
    rw [AsyncMachine.bind]
    constructor
    · rintro ⟨out,u,step,after⟩
      obtain ⟨rfl,rfl⟩ := (unbound (name := x) (s := {}) rfl next).mp step
      have done : Flow.Runs machine (.done ()) ({} : Runtime.State) () t :=
        AsyncMachine.relation.mp after
      exact (Flow.Runs.done_iff.mp done).2.symm
    · rintro rfl
      exact ⟨_,_,(unbound (name := x) (s := {}) rfl next).mpr ⟨rfl,rfl⟩,
        Flow.VM.execution_iff.mpr .done⟩

theorem sequence_iff (next : Right) :
    Ends (Flow.Series.compile (statement strict next) p) {} () t ↔
    Numeral.Runs strict p ∧ t = {} := by
  induction p with
  | nil =>
    rw [AsyncMachine.relation,Flow.Series.empty]
    exact ⟨fun eq => ⟨.done,eq.symm⟩,fun h => h.2.symm⟩
  | cons first rest ih =>
    rw [AsyncMachine.relation,Flow.Series.cons]
    constructor
    · rintro ⟨u,head,tail⟩
      obtain ⟨ok,rfl⟩ := (statement_iff next).mp (AsyncMachine.relation.mpr head)
      obtain ⟨more,same⟩ := ih.mp (AsyncMachine.relation.mpr tail)
      exact ⟨.next ok more,same⟩
    · rintro ⟨all,same⟩
      cases all with
      | next head tail =>
        exact ⟨{},AsyncMachine.relation.mp ((statement_iff next).mpr ⟨head,rfl⟩),
          AsyncMachine.relation.mp (ih.mpr ⟨tail,same⟩)⟩

def Script (strict : Bool) (src : String) :=
  ∃ head body ts p, src = script strict (head ++ body) ∧ headerGrammar head = true ∧
    Scanner.Scanned false (bytes body) ts ∧ parse ts = some p ∧
    ∀ next, Ends (Flow.Series.compile (statement strict next) p) {} () {}

theorem file : Numeral.Pass strict src ↔ Script strict src := by
  constructor
  · rintro ⟨head,body,ts,q,same,ok,read,parsed,ran⟩
    exact ⟨head,body,ts,q,same,(headerOK_eq head).symm.trans ok,read,parsed,
      fun next => (sequence_iff next).mpr ⟨ran,rfl⟩⟩
  · rintro ⟨head,body,ts,q,same,ok,read,parsed,ran⟩
    let next : Right := fun _ => .blocked "unreachable right operand"
    exact ⟨head,body,ts,q,same,(headerOK_eq head).trans ok,read,parsed,
      ((sequence_iff next).mp (ran next)).1⟩

end JsProof.JSCert.Registered.NumeralRuntime

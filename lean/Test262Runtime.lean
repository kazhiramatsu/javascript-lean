import Test262RuntimeParse
import Test262RuntimeStep

/-! Outcomes of complete negative Scripts. A throw skips the remaining
statements and exits any local frame. The global store is preserved.
The parser is run on the whole Script before any instruction executes. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Runtime

def unwind (s : State) : State := { s with localFrame := none }

def execute (strict : Bool) : Outcome → List Op → Option Outcome
  | ⟨s, some e⟩, _ => some (abrupt (unwind s) e)
  | ⟨s, none⟩, [] => some (normal s)
  | ⟨s, none⟩, op :: rest =>
    (step strict s op).bind (fun next => execute strict next rest)

inductive Runs (strict : Bool) : Outcome → List Op → Outcome → Prop where
  | done : Runs strict (normal s) [] (normal s)
  | stop : Runs strict (abrupt s e) rest (abrupt (unwind s) e)
  | next : step strict s op = some mid → Runs strict mid rest final →
      Runs strict (normal s) (op :: rest) final

theorem Runs.execute {strict start body result} (h : Runs strict start body result) :
    Runtime.execute strict start body = some result := by
  induction h with
  | done => rfl
  | @stop s e rest => cases rest <;> rfl
  | next step _ ih => rw [normal, Runtime.execute, step]; exact ih

theorem execute_iff {strict start body result} :
    execute strict start body = some result ↔ Runs strict start body result := by
  refine ⟨fun h => ?_, Runs.execute⟩
  induction body generalizing start with
  | nil =>
    obtain ⟨s, _ | e⟩ := start
    · cases h; exact .done
    · cases h; exact .stop
  | cons op rest ih =>
    obtain ⟨s, _ | e⟩ := start
    · cases eff : step strict s op with
      | none => simp [execute, eff] at h
      | some mid =>
        rw [execute, eff] at h
        exact .next eff (ih (start := mid) h)
    · cases h; exact .stop

theorem Runs.unique {strict start body a b}
    (ha : Runs strict start body a) (hb : Runs strict start body b) :
    a = b := Option.some.inj (ha.execute.symm.trans hb.execute)

theorem no_rollback {strict s op after e} (failure : step strict s op = some (abrupt after e))
    (rest : List Op) :
    Runs strict (normal s) (op :: rest) (abrupt (unwind after) e) ∧
      (unwind after).properties = after.properties ∧ (unwind after).lexical = after.lexical :=
  ⟨.next failure .stop, rfl, rfl⟩

theorem global_failure {bs : List Binding} {b : Binding} (mem : b ∈ bs)
    (lexical : b.kind ≠ .variable) (protectedName : restricted b.name = true)
    (strict : Bool) (rest : List Op) :
    Runs strict (instantiate bs) rest (abrupt {} .syntaxError) := by
  rw [protected_global mem lexical protectedName]
  exact .stop

inductive Mode where
  | sloppy | strict | raw
  deriving Repr, DecidableEq, Lean.ToExpr

def Mode.strictCode : Mode → Bool
  | .strict => true
  | _ => false

def Mode.rawCode : Mode → Bool
  | .raw => true
  | _ => false

def run (mode : Mode) (text : String) : Option Outcome := do
  let ts ← tokenize mode.strictCode text
  let p ← parse mode.rawCode ts
  execute mode.strictCode (instantiate p.globals) p.body

def check (mode : Mode) (text : String) (e : Error) : Bool :=
  match run mode text with
  | none => false
  | some r => decide (r.error = some e)

def Finishes (mode : Mode) (text : String) (r : Outcome) : Prop :=
  ∃ ts p, input mode.strictCode text = some (Negative.bytes text) ∧
    Lex.Scanned true true (Negative.bytes text) ts ∧
    parse mode.rawCode ts = some p ∧ (p.globals.map Binding.name).Nodup ∧
    Runs mode.strictCode (instantiate p.globals) p.body r

def Throws (mode : Mode) (text : String) (e : Error) : Prop :=
  ∃ after, Finishes mode text (abrupt after e)

theorem run_sound {mode text r} (h : run mode text = some r) :
    Finishes mode text r := by
  cases lex : tokenize mode.strictCode text with
  | none => simp [run, lex] at h
  | some ts =>
    cases syn : parse mode.rawCode ts with
    | none => simp [run, lex, syn] at h
    | some p =>
      simp [run, lex, syn] at h
      exact ⟨ts, p, input_eq _ _, tokenize_sound lex, syn, parse_unique syn, execute_iff.mp h⟩

theorem sound {mode text e} (h : check mode text e = true) : Throws mode text e := by
  cases answer : run mode text with
  | none => simp [check, answer] at h
  | some r =>
    obtain ⟨after, reason⟩ := r
    simp [check, answer] at h
    subst reason
    exact ⟨after, run_sound answer⟩

theorem Finishes.unique {mode text a b} (ha : Finishes mode text a) (hb : Finishes mode text b) :
    a = b := by
  obtain ⟨_, _, _, la, pa, _, ra⟩ := ha
  obtain ⟨_, _, _, lb, pb, _, rb⟩ := hb
  cases la.unique lb
  cases Option.some.inj (pa.symm.trans pb)
  exact ra.unique rb

theorem Throws.unique {mode text x y} (a : Throws mode text x) (b : Throws mode text y) :
    x = y := by
  obtain ⟨_, ha⟩ := a
  obtain ⟨_, hb⟩ := b
  exact Option.some.inj (congrArg Outcome.error (ha.unique hb))

theorem Throws.not_normal {mode text x s} (a : Throws mode text x) :
    ¬Finishes mode text (normal s) := by
  obtain ⟨_, h⟩ := a
  intro normal
  cases h.unique normal

end JsProof.Test262.Runtime

import FlowClassLiteralStep

/-! An exact bridge to the executable checker and a one-way projection
    into the older, more permissive execution relation. No claim of
    completeness for that relation is needed to replay a checked file. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 11000
namespace JsProof.Test262.ObjectLiteral.LiteralFlow
open Values (Datum Text)
open Objects
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements isolate)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

def history (r : ResultState) : Log × Store := (r.events,r.final)

def block (requireOwn helper : Bool) (ss : List Statement) : Code Log :=
  Flow.Batches.compile (instruction requireOwn helper) ss

theorem block_effect (helper ss h) :
    effect (block true helper ss) h = (execute helper h ss).map history := by
  apply Flow.Linear.Journal.exact_run
    (step := fun s c => (step helper s c).map pack)
    (walk := fun s cs => (execute helper s cs).map history)
    (step_effect helper) (fun _ => rfl)
  intro s c cs
  rw [execute]
  cases step helper s c with
  | none => rfl
  | some r =>
    rcases r with ⟨a,e⟩
    dsimp only [pack,Option.bind_eq_bind,Option.map_some,Option.bind_some]
    cases execute helper a cs with
    | none => rfl
    | some t => cases e <;> rfl

theorem join {requireOwn helper ss rest h t log} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (block requireOwn helper (ss ++ rest)) h)
      (Flow.VM.start (.done log) t) ↔
    ∃ left m right,
      Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (block requireOwn helper ss) h)
        (Flow.VM.start (.done left) m) ∧
      Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (block requireOwn helper rest) m)
        (Flow.VM.start (.done right) t) ∧ log = left ++ right :=
  Flow.Linear.Journal.append

def compile (requireOwn helper : Bool) : Program → Code Log
  | .statements ss => (setup ss).bind fun _ => block requireOwn helper ss
  | .missing localName x =>
    insist (Realm.scriptIdentifier x) <|
    insist (decide (localName ≠ some x)) (.done [.referenceError])

theorem compiled (helper p) :
    effect (compile true helper p) (initial []) = (p.run helper).map history := by
  cases p with
  | statements ss =>
    rw [compile,sequence,setup_effect]
    exact block_effect helper ss (initial ss)
  | missing localName x =>
    rw [compile,Program.run,missing]
    cases Realm.scriptIdentifier x <;> cases decide (localName ≠ some x) <;> rfl

def Traced (requireOwn helper : Bool) (p : Program) (r : ResultState) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile requireOwn helper p) (initial []))
    (Flow.VM.start (.done r.events) r.final)

theorem traced_iff {helper p r} :
    Traced true helper p r ↔ p.run helper = some r := by
  rw [Traced,Flow.Linear.trace_iff,compiled]
  cases p.run helper with
  | none => exact ⟨(fun no => nomatch no),(fun no => nomatch no)⟩
  | some u =>
    cases u
    cases r
    constructor <;> intro eq <;> cases eq <;> rfl

theorem sound {helper p r} (run : Traced true helper p r) :
    ObjectLiteral.Executed helper p r :=
  executed (traced_iff.mp run)

theorem check_iff {helper} {p : Program} :
    (∃ r, Traced true helper p r) ↔ p.check helper = true := by
  rw [Program.check]
  constructor
  · rintro ⟨r,run⟩
    rw [traced_iff.mp run]
    rfl
  · intro ok
    cases ran : p.run helper with
    | none => rw [ran] at ok; cases ok
    | some r => exact ⟨r,traced_iff.mpr ran⟩

def CheckedPass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p r, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Traced true helper p r

theorem checked_iff {helper strict effective} :
    CheckedPass helper strict effective ↔
      ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.check helper = true := by
  constructor
  · rintro ⟨ts,p,r,lex,parsed,run⟩
    exact ⟨ts,p,lex,parsed,check_iff.mp ⟨r,run⟩⟩
  · rintro ⟨ts,p,lex,parsed,ok⟩
    obtain ⟨r,run⟩ := check_iff.mpr ok
    exact ⟨ts,p,r,lex,parsed,run⟩

theorem CheckedPass.pass {helper strict effective} (done : CheckedPass helper strict effective) :
    ObjectLiteral.Pass helper strict effective := by
  obtain ⟨ts,p,r,lex,parsed,run⟩ := done
  exact ⟨ts,p,lex,parsed,r,sound run⟩

theorem checked_pass {src header body : String} {ts : Tokens} {p : Program} {helper : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check helper = true) (strict : Bool) :
    CheckedPass helper strict (script strict src) :=
  checked_iff.mpr ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,ok⟩

end JsProof.Test262.ObjectLiteral.LiteralFlow

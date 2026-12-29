import Test262AtomicAccessRead

/-!
File-level replay validates the required helper set alongside source, request shape, callback expansion and effects. For every host state, all admitted calls end before the supplied success continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicAccess
open JsProof.Objects.TypedArrays (Element Witness Fixed)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)

def succeeds (strict : Bool) (p : Program) := (run strict p).isSome

def check (p : Program) := succeeds false p && succeeds true p

def Effects (p : Program) := ∀ strict, ∃ last, Runs strict p last

theorem succeeds_iff {p mode} : succeeds mode p = true ↔ ∃ last, Runs mode p last := by
  constructor
  · intro ok
    cases result : run mode p with
    | none => rw [succeeds,result] at ok; cases ok
    | some last => exact ⟨last,run_iff.mp result⟩
  · rintro ⟨last,ok⟩
    rw [succeeds,run_iff.mpr ok]; rfl

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩ mode
    cases mode
    · exact succeeds_iff.mp a
    · exact succeeds_iff.mp b
  · intro ok
    exact ⟨succeeds_iff.mpr (ok false),succeeds_iff.mpr (ok true)⟩

def Pass (strict : Bool) (src : String) :=
  ∃ ts p last, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs strict p last

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) := by
  obtain ⟨last,run⟩ := (check_iff p).mp ok strict
  exact ⟨ts,p,last,lexedWith lex bind comment tokens strict,parsed,run⟩

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : succeeds false p = true) : Pass false (script false raw) := by
  obtain ⟨last,run⟩ := succeeds_iff.mp ok
  exact ⟨ts,p,last,lexedWith lex bind comment tokens false,parsed,run⟩

theorem pass_strict {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : succeeds true p = true) : Pass true (script true raw) := by
  obtain ⟨last,run⟩ := succeeds_iff.mp ok
  exact ⟨ts,p,last,lexedWith lex bind comment tokens true,parsed,run⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ succeeds strict p = true := by
  obtain ⟨ts,p,last,tokens,parsed,steps⟩ := ok
  exact ⟨ts,p,tokens,parsed,succeeds_iff.mpr ⟨last,steps⟩⟩


def checkAs (h : Includes) (p : Program) : Bool :=
  decide (p.roster.includes = h) && check p

def PassAs (h : Includes) (strict : Bool) (src : String) :=
  ∃ ts p last, LexedWith lex strict src ts ∧ parse ts = some p ∧
    p.roster.includes = h ∧ Runs strict p last

theorem pass_as {raw header body : String} {ts p h}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : checkAs h p = true) (strict : Bool) : PassAs h strict (script strict raw) := by
  obtain ⟨roster,checked⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨last,run⟩ := (check_iff p).mp checked strict
  exact ⟨ts,p,last,lexedWith lex bind comment tokens strict,parsed,of_decide_eq_true roster,run⟩

theorem PassAs.script (ok : PassAs h strict src) : Pass strict src := by
  obtain ⟨ts,p,last,tokens,parsed,_,run⟩ := ok
  exact ⟨ts,p,last,tokens,parsed,run⟩

theorem PassAs.observes (ok : PassAs includes strict src) :
    ∃ ts p last, LexedWith lex strict src ts ∧ readProgram ts = some (p,[]) ∧
      p.roster.includes = includes ∧ Runs strict p last ∧
      p.op.slots.length = p.args.length ∧ last.probes = p.probes ∧ last.finished = true ∧
      ∀ q ∈ p.roster.trials, ∀ (A S : Type) (seed : Request (List Hook × S)),
        ∃ req, q.request seed recordHooks = some req ∧
          ∀ (resume : Location → List Hook × S → Except Fault A × List Hook × S) hs state,
            invoke p.op q.receiver.target req resume (hs,state) =
              (.error q.fault,hs ++ q.hooks,state) := by
  obtain ⟨ts,p,last,tokens,parsed,roster,ran⟩ := ok
  obtain ⟨arity,probes,done⟩ := ran.complete
  exact ⟨ts,p,last,tokens,consumed parsed,roster,ran,arity,probes,done,
    fun _ member A _ seed => ran.isolated (A:=A) member seed⟩

end JsProof.Test262.AtomicAccess

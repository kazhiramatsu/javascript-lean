import Test262AnnexLocalRead

/-!
The host flag is determined solely by the parsed program. An empty list of original assertions requires the duplicate declarations model to finish successfully. Both thrown errors in the host case are consumed by the surrounding assert.throws calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexLocal
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get invoke)
open AnnexBarrier (Layer Eligible Entered Cell names prepare enterBlock enter_iff prepare_iff)
open LexicalInit (Store reserve install initialized)

def Program.wanted (p : Program) : Output :=
  ⟨p.expected.map Literal.value,if p.topic.host then [.syntax,.reference] else []⟩

def checkKind (host : Bool) (p : Program) : Bool :=
  decide (host = p.topic.host) && decide (execute p.topic = some p.wanted)

def Verified (flag : Bool) (p : Program) :=
  flag = p.topic.host ∧ p.topic.valid ∧ p.topic.model = p.wanted

theorem check_iff : checkKind flag p = true ↔ Verified flag p := by
  rw [checkKind,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,execute_iff]
  rfl

def Pass (host strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Verified host p

theorem pass_sloppy {raw header body : String} {ts p flag}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : checkKind flag p = true) : Pass flag false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass flag strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ checkKind flag p = true := by
  obtain ⟨mode,ts,p,toks,parsed,result⟩ := ok
  exact ⟨mode,ts,p,toks,parsed,check_iff.mpr result⟩

theorem no_strict (src flag) : ¬Pass flag true src := fun h => nomatch h.1


theorem Pass.observes (ok : Pass flag strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ readProgram ts = some (p,[]) ∧
      flag = p.topic.host ∧ execute p.topic = some p.wanted ∧
      p.topic.model.readings = p.expected.map Literal.value ∧
      p.topic.model.errors = (if flag then [.syntax,.reference] else []) := by
  obtain ⟨_,ts,p,toks,parsed,kind,valid,eq⟩ := ok
  refine ⟨ts,p,toks,consumed parsed,kind,(execute_iff _).mpr ⟨valid,eq⟩,?_,?_⟩
  · rw [eq];rfl
  · rw [kind,eq];rfl

theorem Pass.host (ok : Pass true strict src) :
    ∃ ts raw, LexedWith lex strict src ts ∧
      readProgram ts = some (⟨.collision raw,[]⟩,[]) ∧
      AnnexConflict.Decoded secondScript [raw] () ∧
      conflict = some [.syntax,.reference] := by
  obtain ⟨_,ts,⟨topic,expected⟩,toks,parsed,kind,valid,eq⟩ := ok
  cases topic <;> try cases kind
  rename_i raw
  have none : expected = [] := by
    cases expected with
    | nil => rfl
    | cons x xs => cases eq
  subst expected
  exact ⟨ts,raw,toks,consumed parsed,recovered valid,stopped.2.2.2.2.2.2⟩

end JsProof.Test262.AnnexLocal

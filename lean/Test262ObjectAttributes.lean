import Test262ObjectAttributesRead

/-!
Successful Scripts end with a skipped throw and normal undefined completion. The observed output records all retained state. Both ordinary modes are checked for loops. Strict failure prevents either rejected attribute operation from being classified as a two-mode success.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ObjectAttributes
open Values (Text Number)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open ReferenceDelete (context start put read own ordinary constant)
open ReferenceFields (World get write hooks CheckedGet CheckedSet)
open AnnexProperty (allowed permit)
open AccessorCatalogue (Family realm numeric)

/-- Any extra invisible entries, including host-provided nonenumerable
properties, leave the target and the body unobserved. -/
theorem no_entries {S : Type} {h u t : Objects.Heap S} {i names keys}
    {body : Objects.ForIn.Body S}
    (walk : Objects.ForIn.Walk Objects.ForIn.still h (Objects.ForIn.start i) names u)
    (absent : ∀ k, ¬Objects.ForIn.Visible h (some i) k)
    (actual : Objects.ForIn.Walk body h (Objects.ForIn.start i) keys t) :
    keys = [] ∧ t = h := by
  obtain ⟨rfl,_,visible⟩ := walk.exact i
  cases names with
  | nil => exact actual.deterministic (unentered walk body)
  | cons k _ => exact False.elim (absent k ((visible k).mp (.head _)))

def check (p : Program) := succeeds false p && succeeds true p
def single (p : Program) := p.sloppy && succeeds false p

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ Read.script ts = some (p,[]) ∧
    execute strict p = some (final p)

theorem pass {raw header body : String} {ts p strict}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ran : succeeds strict p = true) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parse_iff.mp parsed,realized.mpr ⟨ran,rfl⟩⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ran : check p = true) (strict) : Pass strict (script strict raw) := by
  apply pass bind comment tokens parsed
  cases strict
  · exact (Bool.and_eq_true_iff.mp ran).1
  · exact (Bool.and_eq_true_iff.mp ran).2

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ran : single p = true) : Pass false (script false raw) :=
  pass bind comment tokens parsed (Bool.and_eq_true_iff.mp ran).2

theorem replay {strict src} : Pass strict src ↔
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ succeeds strict p = true := by
  constructor
  · rintro ⟨ts,p,seen,read,ok⟩
    exact ⟨ts,p,seen,parse_iff.mpr read,(realized.mp ok).1⟩
  · rintro ⟨ts,p,seen,parsed,ok⟩
    exact ⟨ts,p,seen,parse_iff.mp parsed,realized.mpr ⟨ok,rfl⟩⟩

end JsProof.Test262.ObjectAttributes

import Test262ReferenceVoidRead

/-!
Each admitted script has a proof of its actual final heap and completion value, for arbitrary behavior of the unused diagnostic branch. The mode check is exact on the closed vocabulary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceVoid
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor)
open Objects.Compound
open WithEval (globalScope)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open FunctionReturn (enter)
open StaticArrow (directive appendValue finishScript)

def succeeds (strict : Bool) (p : Program) := !p.sloppy || !strict
def check (p : Program) := succeeds false p && succeeds true p
def singleCheck (p : Program) := p.sloppy && succeeds false p

def Executes (strict : Bool) (p : Program) :=
  ∀ fail, run fail strict p = some (.normal (completion strict p),final p)

theorem succeeds_iff : succeeds strict p = true ↔ Executes strict p := by
  simp only [succeeds,Bool.or_eq_true,Bool.not_eq_true']
  exact checked_iff

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ Read.script ts = some (p,[]) ∧ Executes strict p

theorem pass {raw header body : String} {ts p strict}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ran : succeeds strict p = true) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parse_iff.mp parsed,succeeds_iff.mp ran⟩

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
    (ran : singleCheck p = true) : Pass false (script false raw) :=
  pass bind comment tokens parsed (Bool.and_eq_true_iff.mp ran).2

theorem replay (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ succeeds strict p = true := by
  obtain ⟨ts,p,seen,read,ok⟩ := ok
  exact ⟨ts,p,seen,parse_iff.mpr read,succeeds_iff.mpr ok⟩

end JsProof.Test262.ReferenceVoid

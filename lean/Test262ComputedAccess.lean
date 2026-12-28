import Test262ComputedAccessParse
import Test262ComputedAccessFlow

/-!
Source-bound duplicate accessor checks, including prototype receivers and uncaught Test262Error traps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedAccess
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open Objects.Properties (Fields)
open ComputedOrder (Atom)
open JsProof.Test262.Runtime (Tokens Lexeme)
def initial : Store := {extra := {}}

def run (p : Program) := fold (perform p.setter) initial p.groups

def check (p : Program) : Bool :=
  match run p with
  | none => false
  | some h => h.extra.supported

def Effects (p : Program) :=
  ∃ final, Steps (Performed p.setter) initial p.groups final ∧ final.extra.supported = true

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  constructor
  · intro ok
    cases ran : run p with
    | none => rw [check,ran] at ok; cases ok
    | some final =>
      rw [check,ran] at ok
      exact ⟨final,(fold_iff perform_iff).mp ran,ok⟩
  · rintro ⟨final,ran,live⟩
    have eq : run p = some final := (fold_iff perform_iff).mpr ran
    rw [check,eq]
    exact live

theorem Effects.every {p : Program} (ok : Effects p) {g op}
    (group : g ∈ p.groups) (member : op ∈ g.operations) :
    ∃ f before after, Step f before op after := by
  obtain ⟨_,execution,_⟩ := ok
  obtain ⟨_,_,f,_,_,_,_,calls⟩ := execution.each group
  exact ⟨f,calls.each member⟩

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

end JsProof.Test262.ComputedAccess

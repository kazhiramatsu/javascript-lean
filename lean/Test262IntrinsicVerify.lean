import Test262IntrinsicVerifyRead
import Test262IntrinsicVerifyProbe

/-!
Strict and non-strict Script certificates include the helper's terminal heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicVerify
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Program.Executes (p : Program) (s : Site) : Prop :=
  ∀ (S : Type) (r : Layout S) (call : Calls S), Prepared r p s →
    Observed r p s ∧ ∃ t, ProbedAt r s call t ∧ Finished r s t ∧
      ∀ u, ProbedAt r s call u → u = t

def Program.Success (p : Program) : Prop :=
  ∃ s, Approved p s ∧ p.Executes s

theorem Approved.executes {p : Program} {s : Site} (ok : Approved p s) : p.Executes s := by
  intro S r call ready
  obtain ⟨t,result⟩ := probe ok ready call
  exact ⟨ready.observed ok,t,result,result.finished ready,fun _ alt => alt.deterministic result⟩

theorem check_iff {p : Program} : p.check = true ↔ p.Success := by
  rw [approved_iff]
  exact ⟨fun ⟨s,ok⟩ => ⟨s,ok,ok.executes⟩,fun ⟨s,ok,_⟩ => ⟨s,ok⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp checked⟩
end JsProof.Test262.IntrinsicVerify

import FlowClassicForScript
import Test262ClassicFor

/-!
The source bridge quantifies over any finite VM execution. Its unique
head count of one is a theorem, so the source check's finite bound
does not silently truncate other executions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicFor (Input Store point prototypes proto remember)
open Objects.Properties (truthy)
variable {x : Input} {v : Objects.Value} {h : Store}
open ClassicFor (Final Block before assertion)
variable {p : ClassicFor.Program} {n : Nat} {b : Block}
  {s : ClassicFor.Frame} {r : Final ClassicFor.Frame}


open ClassicFor (parse check)
open AsyncFromSync (lexAll)
variable {strict : Bool} {src : String}


def Observed (p : ClassicFor.Program) := ∃ n r h, Delivered p n r h

theorem observed_iff : Observed p ↔ ClassicFor.Observed p := by
  constructor
  · rintro ⟨n,r,h,run⟩
    obtain ⟨v,first,front,last⟩ := delivered_iff.mp run
    exact ⟨v,h,n,r,create_iff.mp first,(execution_iff (branch_models _)).mp front,last⟩
  · rintro ⟨v,h,n,r,first,front,last⟩
    exact ⟨n,r,h,delivered_iff.mpr ⟨v,create_iff.mpr first,
      (execution_iff (branch_models _)).mpr front,last⟩⟩

theorem checked (ok : Observed p) :
    ∃ r, Delivered p 1 r r.state.heap ∧ r.state.i = some 0 ∧
      truthy r.state.operand = p.input.condition ∧ ClassicFor.Post p.block r := by
  obtain ⟨v,h,r,made,yes,run,i,same,arg,post,returned⟩ := ClassicFor.post (observed_iff.mp ok)
  refine ⟨r,?_,i,arg ▸ yes,post⟩
  rw [same,delivered_iff]
  exact ⟨v,create_iff.mpr made,(execution_iff (branch_models _)).mpr run,returned⟩

theorem check_iff : check p = true ↔ Observed p := ClassicFor.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff : Pass strict src ↔ ClassicFor.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl observed_iff)

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay (h : Pass strict src) :
    ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ check p = true :=
  ClassicFor.replay (pass_iff.mp h)

end JsProof.Test262.ClassicForComposition

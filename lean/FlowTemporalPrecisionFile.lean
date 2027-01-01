import FlowTemporalPrecisionPost

/-!
Preserve both pieces of the certificate. Every live, pristine realm
admits a VM execution, and a concrete realm witnesses non-vacuity.
Explicit getters and the duration helper retain distinct profile bits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrecisionComposition
open Objects Objects.Temporal TemporalPrecision
open GeneratorMeta (V key ascii)
open TemporalInvalid (Site Live)
open TemporalRound (Point Held Created)
open TemporalDelta (Pair site operand)
open TemporalConstruct (Literal)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open Values (Text)
open Precision (Fields Settings)
variable {S : Type} {w t u v z : World S} {r : TemporalInvalid.Realm}
  {strict helper since : Bool} {p : TemporalPrecision.Program}
  {sys : Machine S} {i j k fn : ObjectId} {a b : Point}
  {q : Query} {s : Settings} {bag : Bag} {d : Duration} {f : Family}
  {ctx : Context} {loc dest : Env ObjectId}

def File (helper strict : Bool) (p : TemporalPrecision.Program) :=
  let c := p.context helper
  c.site.target.Listed ∧ p.steps.any Instruction.tests = true ∧
    ∀ (S : Type) (r : TemporalInvalid.Realm) fn (w : World S),
      Live r c.site w → Pristine r fn w → ∃ z, Executes strict c r fn [] p.steps w z

theorem file_iff : File helper strict p ↔ Verified helper strict p := by
  constructor
  · rintro ⟨listed,test,all⟩
    refine ⟨listed,test,?_⟩
    intro S r fn w live clean
    obtain ⟨z,exec⟩ := all S r fn w live clean
    have run := execution_iff.mp exec
    exact ⟨z,run,(runs_size run).1⟩
  · rintro ⟨listed,test,all⟩
    refine ⟨listed,test,?_⟩
    intro S r fn w live clean
    obtain ⟨z,run,_⟩ := all S r fn w live clean
    exact ⟨z,execution_iff.mpr run⟩

def Realized (helper strict : Bool) (p : TemporalPrecision.Program) :=
  let c := p.context helper
  ∃ r fn, ∃ w z : World Unit, Live r c.site w ∧ Pristine r fn w ∧
    Executes strict c r fn [] p.steps w z ∧ w.extendsHeap z ∧
    z.heap.nodes.length = w.heap.nodes.length + count p.steps ∧ z.symbol = w.symbol

theorem realized (h : File helper strict p) : Realized helper strict p := by
  obtain ⟨r,fn,w,live,clean⟩ := witness (p.context helper).site
  obtain ⟨z,run⟩ := h.2.2 Unit r fn w live clean
  exact ⟨r,fn,w,z,live,clean,run,runs_size (execution_iff.mp run)⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File helper strict p

theorem pass_iff {effective : String} :
    Pass helper strict effective ↔ TemporalPrecision.Pass helper strict effective :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right' (and_congr_right' file_iff)

def Certified (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File helper strict p ∧
    Realized helper strict p

theorem certify {source : String} (ok : Pass helper strict source) :
    Certified helper strict source := by
  obtain ⟨ts,p,lex,read,valid⟩ := ok
  exact ⟨ts,p,lex,read,valid,realized valid⟩

theorem certified_iff {effective : String} :
    Certified helper strict effective ↔ TemporalPrecision.Certified helper strict effective := by
  constructor
  · rintro ⟨ts,p,lex,read,valid,r,fn,w,z,live,clean,run,ext,_⟩
    exact ⟨ts,p,lex,read,file_iff.mp valid,r,fn,w,z,live,clean,execution_iff.mp run,ext⟩
  · rintro ⟨ts,p,lex,read,valid,r,fn,w,z,live,clean,run,_⟩
    exact ⟨ts,p,lex,read,file_iff.mpr valid,r,fn,w,z,live,clean,execution_iff.mpr run,runs_size run⟩

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check helper p = true) (strict : Bool) : Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,file_iff.mpr (verified ok strict)⟩

end JsProof.Test262.TemporalPrecisionComposition

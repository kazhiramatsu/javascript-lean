import FlowIntrinsicVerifyRun
import Test262IntrinsicVerifyWitness

/-!
The original two source modes and the approved intrinsic site remain
explicit. Quantify over every prepared layout and callback, including
additional heap state. The standard fixture witnesses that this domain
is inhabited for every approved site.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicVerifyComposition
open Objects IntrinsicVerify IntrinsicPlans
open IntrinsicOwn (Reads HasSlot)
open GeneratorMeta (V key)
open Flow (Runs)
variable {S : Type} {r : Layout S} {p : IntrinsicVerify.Program} {s : Site}
  {h t u : Heap S} {i : ObjectId} {k : Key} {v x : V}
  {target : Target} {call : Calls S}

def Universal (p : IntrinsicVerify.Program) (s : Site) :=
  ∀ (S : Type) (r : Layout S) (call : Calls S) (e : Expansion S), Prepared r p s →
    ∃ t, Run e call r p s t ∧ Finished r s t ∧ ∀ u, Run e call r p s u → u = t

theorem execution_iff (ok : Approved p s) : Universal p s ↔ p.Executes s := by
  constructor
  · intro all S r call ready
    let e : Expansion S := fun _ => .blocked "unrelated property request"
    obtain ⟨t,trace,done,only⟩ := all S r call e ready
    obtain ⟨obs,result⟩ := (trace_iff ok ready).mp trace
    exact ⟨obs,t,result,done,fun u other => only u ((trace_iff ok ready).mpr ⟨obs,other⟩)⟩
  · intro all S r call e ready
    obtain ⟨obs,t,result,done,only⟩ := all S r call ready
    exact ⟨t,(trace_iff ok ready).mpr ⟨obs,result⟩,done,
      fun u other => only u ((trace_iff ok ready).mp other).2⟩

def Success (p : IntrinsicVerify.Program) := ∃ s, Approved p s ∧ Universal p s

theorem program_iff : Success p ↔ p.Success :=
  exists_congr fun _ => and_congr_right fun ok => execution_iff ok

theorem realized (ok : Success p) (call : Calls Unit) (e : Expansion Unit) :
    ∃ s t, Approved p s ∧ Run e call (layout p.target s) p s t ∧
      Finished (layout p.target s) s t := by
  obtain ⟨s,approved,all⟩ := ok
  obtain ⟨t,trace,done,_⟩ := all Unit _ call e approved.realized
  exact ⟨_,_,approved,trace,done⟩

theorem check_iff : p.check = true ↔ Success p :=
  IntrinsicVerify.check_iff.trans program_iff.symm

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Success p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ IntrinsicVerify.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right' (and_congr_right' program_iff)

theorem pass {src header body : String} {ts : Tokens} {p : IntrinsicVerify.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp checked⟩

end JsProof.Test262.IntrinsicVerifyComposition

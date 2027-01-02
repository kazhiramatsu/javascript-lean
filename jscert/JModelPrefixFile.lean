import JModelPrefixSequence
import JModelPipeline
import FlowLinear

/-!
A file path starts with the original decoder and ends with a list of
numbers. No global or object is written. The caller can reuse the same
answers on another heap, under a different approximation policy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.NumberPrefix
open Test262 Test262.NumericPrefix
open Values (Number Text Datum)
open Objects (Heap)
open Flow (Plan Runs System)
variable {S Q R : Type} {ops : Objects.Strings.Ops S} {sys : System (Heap S) Q R}
  {h t : Heap S} {p : Policy} {n : Number} {e : Expected} {q : Probe}
  {qs : List Probe} {ys : List Number}

variable {a : NumericPrefix.Program} {strict : Bool} {input src : String}

theorem resume_after {A : Type} {v : A} {k : List Number → Plan (Heap S) Q R A}
    (same : ops.codec = flat.codec) (answers : Answers NumericPrefix.reject qs ys) :
    Runs sys ((runAll ops p qs).bind k) h v t ↔ Runs sys (k ys) h v t := by
  have done : Runs sys (runAll ops p qs) h ys h := (all_iff same).mpr ⟨answers.every p,rfl⟩
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,ok,tail⟩
    obtain ⟨rfl,rfl⟩ := Runs.deterministic done ok
    exact tail
  · exact fun ok => ⟨_,_,done,ok⟩

def FilePath (input : String) (a : NumericPrefix.Program) (ys : List Number) :=
  ∀ (p : Policy) (S Q R : Type) (ops : Objects.Strings.Ops S), ops.codec = flat.codec →
    ∀ (exp : Flow.Expansion (Heap S) Q R) (h : Heap S),
    Flow.VM.Trace exp (Flow.VM.start
      ((decode lex parse input).bind fun ast =>
        (runAll ops p ast.probes).bind fun result => .done (ast,result)) h)
      (Flow.VM.start (.done (a,ys)) h)

def Source (strict : Bool) (src : String) :=
  ∃ head input a ys, src = script strict (head ++ input) ∧ headerGrammar head = true ∧
    a.probes ≠ [] ∧ (∀ q ∈ a.probes, Row a.op q) ∧ FilePath input a ys

theorem file : NumericPrefix.Pass strict src ↔ Source strict src := by
  constructor
  · rintro ⟨ts,a,⟨head,input,same,h,scan⟩,read,ok⟩
    obtain ⟨nonempty,all⟩ := ok NumericPrefix.reject
    obtain ⟨ys,answers⟩ := collect all
    refine ⟨head,input,a,ys,same,(headerOK_eq head).symm.trans h,nonempty,parsed read,?_⟩
    intro p S Q R ops codec exp w
    exact Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
      ⟨a,w,decode_iff.mpr ⟨ts,scan,read,rfl⟩,(resume_after codec answers).mpr .done⟩)
  · rintro ⟨head,input,a,ys,same,h,nonempty,_,path⟩
    obtain ⟨ast,_,first,rest⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp
      (path NumericPrefix.reject _ _ _ flat rfl Flow.Linear.expansion empty))
    obtain ⟨ts,scan,read,rfl⟩ := decode_iff.mp first
    obtain ⟨_,_,body,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨eq,_⟩ := Runs.done_iff.mp last
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have answers := ((all_iff rfl).mp body).1
    exact ⟨ts,ast,⟨head,input,same,(headerOK_eq head).trans h,scan⟩,read,
      fun p => ⟨nonempty,fun _ mem => (answers.every p).at mem⟩⟩

end JsProof.JSCert.Registered.NumberPrefix

import JModelPipeline
import FlowClassLinearLift

/-!
Read one file, run a closed fragment and resume an unrestricted caller in
the resulting heap. The continuation receives the parsed program as well
as the actual return value. It can also receive a modeled throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ReadProgram
open Flow Test262
open Flow.Linear (Code effect expansion)
variable {T P W A B Q R : Type} {lexer : String → JsProof.Result T}
  {parser : T → Option P} {program : P → Code W A} {ts : T} {p : P}
  {exp : Expansion W Q R} {s t z : W} {value : A} {result : B}
  {body src : String} {strict : Bool} {k : P → A → Plan W Q R B}

def resume (lexer : String → JsProof.Result T) (parser : T → Option P)
    (program : P → Code W A) (body : String) (next : P → A → Plan W Q R B) :
    Plan W Q R B :=
  (decode lexer parser body).bind fun p => (Linear.inject (program p)).bind (next p)

def Trace (code : Code W A) (s : W) (value : A) (t : W) :=
  VM.Trace expansion (VM.start code s) (VM.start (.done value) t)

theorem resume_iff :
    VM.Trace exp (VM.start (resume lexer parser program body k) s)
      (VM.start (.done result) t) ↔
    ∃ ts p v u, lexer body = .ok ts ∧ parser ts = some p ∧ Trace (program p) s v u ∧
      VM.Trace exp (VM.start (k p v) u) (VM.start (.done result) t) := by
  rw [VM.execution_iff,resume,Runs.bind_iff]
  constructor
  · rintro ⟨q,w,read,run⟩
    obtain ⟨tokens,lexed,parsed,rfl⟩ := decode_iff.mp read
    obtain ⟨v,u,called,tail⟩ := Runs.bind_iff.mp run
    exact ⟨tokens,q,v,u,lexed,parsed,VM.execution_iff.mpr (Linear.inject_iff.mp called),
      VM.execution_iff.mpr tail⟩
  · rintro ⟨tokens,q,v,u,lexed,parsed,called,tail⟩
    exact ⟨q,s,decode_iff.mpr ⟨tokens,lexed,parsed,rfl⟩,
      Runs.bind_iff.mpr ⟨v,u,Linear.inject_iff.mpr (VM.execution_iff.mp called),
        VM.execution_iff.mp tail⟩⟩

theorem Trace.unique {code : Code W A} {other : A}
    (first : Trace code s value t) (second : Trace code s other z) :
    value = other ∧ t = z :=
  Prod.mk.inj (Option.some.inj ((Linear.trace_iff.mp first).symm.trans (Linear.trace_iff.mp second)))

theorem continue_iff (read : lexer body = .ok ts) (parsed : parser ts = some p)
    (head : Trace (program p) s value z) :
    VM.Trace exp (VM.start (resume lexer parser program body k) s)
      (VM.start (.done result) t) ↔
    VM.Trace exp (VM.start (k p value) z) (VM.start (.done result) t) := by
  rw [resume_iff]
  constructor
  · rintro ⟨_,_,_,_,lex,parse,trace,tail⟩
    cases read.symm.trans lex
    cases parsed.symm.trans parse
    obtain ⟨rfl,rfl⟩ := head.unique trace
    exact tail
  · exact fun tail => ⟨ts,p,value,z,read,parsed,head,tail⟩

def File (lexer : String → JsProof.Result T) (parser : T → Option P)
    (program : P → Code W A) (s : W) (post : P → A → W → Prop)
    (strict : Bool) (src : String) : Prop :=
  ∃ header body p v t, src = script strict (header ++ body) ∧ headerGrammar header = true ∧
    VM.Trace expansion (VM.start
      (resume lexer parser program body (fun q a => .done (q,a))) s)
        (VM.start (.done (p,v)) t) ∧ post p v t

theorem file_iff {post : P → A → W → Prop} :
    File lexer parser program s post strict src ↔
    ∃ ts p, LexedWith lexer strict src ts ∧ parser ts = some p ∧
      ∃ v t, Trace (program p) s v t ∧ post p v t := by
  constructor
  · rintro ⟨head,input,q,v,u,same,grammar,run,ok⟩
    obtain ⟨tokens,p,a,t,read,parsed,path,tail⟩ := resume_iff.mp run
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp (VM.execution_iff.mp tail)
    cases eq
    exact ⟨tokens,_,⟨head,input,same,(headerOK_eq head).trans grammar,read⟩,
      parsed,_,_,path,ok⟩
  · rintro ⟨tokens,q,⟨head,input,same,valid,read⟩,parsed,a,u,path,ok⟩
    exact ⟨head,input,q,a,u,same,(headerOK_eq head).symm.trans valid,
      resume_iff.mpr ⟨tokens,q,a,u,read,parsed,path,VM.execution_iff.mpr .done⟩,ok⟩

end JsProof.JSCert.Registered.ReadProgram

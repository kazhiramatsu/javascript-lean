import JModelReadProgram

/-!
A total source contract names one parsed program, a set of entry
stores and a relation between the input, return and final store. Require
a witness for the entry condition. This also rules out a contract for
an unparseable file with no callers. Caller permissions and requests
remain active across the boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.ReadProgram
open Flow
variable {T P W A B Q R : Type} {lexer : String → JsProof.Result T}
  {parser : T → Option P} {code : P → Linear.Code W A}
  {body : String} {ts : T} {p : P} {s t u : W} {a : A}

def actual (lexer : String → JsProof.Result T) (parser : T → Option P)
    (code : P → Linear.Code W A) (body : String) : Linear.Code W (P × A) :=
  resume lexer parser code body (fun q a => .done (q,a))

theorem actual_iff :
    Trace (actual lexer parser code body) s (p,a) t ↔
    (∃ ts, lexer body = .ok ts ∧ parser ts = some p) ∧ Trace (code p) s a t := by
  rw [actual,Trace,resume_iff]
  constructor
  · rintro ⟨ts,q,v,u,read,parsed,run,tail⟩
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp (VM.execution_iff.mp tail)
    cases eq
    exact ⟨⟨ts,read,parsed⟩,run⟩
  · rintro ⟨⟨ts,read,parsed⟩,run⟩
    exact ⟨ts,p,a,t,read,parsed,run,VM.execution_iff.mpr .done⟩

theorem actual_of_parse (read : lexer body = .ok ts) (parsed : parser ts = some p) :
    Trace (actual lexer parser code body) s (p,a) t ↔ Trace (code p) s a t :=
  actual_iff.trans (and_iff_right ⟨ts,read,parsed⟩)

theorem next_iff {next : P → A → Plan W Q R B} {sys : System W Q R} {b : B}
    (prefixRun : Trace (actual lexer parser code body) s (p,a) t) :
    Runs sys (resume lexer parser code body next) s b u ↔
      Runs sys (next p a) t b u := by
  obtain ⟨⟨ts,read,parsed⟩,run⟩ := actual_iff.mp prefixRun
  rw [resume,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,more⟩
    obtain ⟨_,lex,parse,rfl⟩ := decode_iff.mp first
    cases read.symm.trans lex
    cases parsed.symm.trans parse
    obtain ⟨_,_,head,tail⟩ := Runs.bind_iff.mp more
    obtain ⟨rfl,rfl⟩ := run.unique (VM.execution_iff.mpr (Linear.inject_iff.mp head))
    exact tail
  · intro tail
    exact ⟨p,s,decode_iff.mpr ⟨ts,read,parsed,rfl⟩,
      Runs.bind_iff.mpr ⟨a,t,Linear.inject_iff.mpr (VM.execution_iff.mp run),tail⟩⟩

structure Total (lexer : String → JsProof.Result T) (parser : T → Option P)
    (code : P → Linear.Code W A) (body : String) (p : P)
    (pre : W → Prop) (post : W → A → W → Prop) : Prop where
  live : ∃ s, pre s
  all : ∀ s, pre s → ∃ a t, Trace (actual lexer parser code body) s (p,a) t ∧ post s a t

variable {pre : W → Prop} {post : W → A → W → Prop}
  {next : P → A → Plan W Q R B} {sys : System W Q R} {goal : Flow.Post W B}

theorem Total.parsed (ok : Total lexer parser code body p pre post) :
    ∃ ts, lexer body = .ok ts ∧ parser ts = some p := by
  obtain ⟨start,valid⟩ := ok.live
  obtain ⟨_,_,trace,_⟩ := ok.all _ valid
  exact (actual_iff.mp trace).1

theorem Total.unique {other : P} {pre' : W → Prop} {post' : W → A → W → Prop}
    (one : Total lexer parser code body p pre post)
    (two : Total lexer parser code body other pre' post') : p = other := by
  obtain ⟨_,a,b⟩ := one.parsed
  obtain ⟨_,c,d⟩ := two.parsed
  cases a.symm.trans c
  exact Option.some.inj (b.symm.trans d)

theorem Total.result (ok : Total lexer parser code body p pre post) (valid : pre s)
    (run : Trace (code p) s a t) : post s a t := by
  obtain ⟨v,u,trace,proof⟩ := ok.all _ valid
  obtain ⟨rfl,rfl⟩ := run.unique (actual_iff.mp trace).2
  exact proof

theorem Total.call (ok : Total lexer parser code body p pre post) (valid : pre s)
    (use : ∀ a t, post s a t → wp sys (next p a) goal t) :
    wp sys (resume lexer parser code body next) goal s := by
  obtain ⟨v,u,trace,proof⟩ := ok.all _ valid
  obtain ⟨result,last,ran,met⟩ := use v u proof
  exact ⟨result,last,(next_iff trace).mpr ran,met⟩

theorem Total.reference {goal : Flow.Post W (P × A)}
    (ok : Total lexer parser code body p pre post) (valid : pre s)
    (use : ∀ a t, post s a t → goal (p,a) t) :
    wp Linear.machine (actual lexer parser code body) goal s := by
  obtain ⟨a,t,ran,holds⟩ := ok.all _ valid
  exact ⟨_,_,VM.execution_iff.mp ran,use a t holds⟩

end JsProof.JSCert.Registered.ReadProgram

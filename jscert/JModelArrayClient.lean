import JModelArrayContinuation

/-!
The execution of a concrete test is usable by arbitrary clients. Fix the
exact bytes and parser result once. After setup and the array steps the
client sees the same heap, independent of the initial caller, expansion
and return type. A rejected suffix cannot be hidden by another prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ArraySegment
open Test262 Flow
variable {W T P Q R A : Type} {exp : Expansion W Q R}
  {lexer : String → JsProof.Result T} {parser : T → Option P}
  {entry : P → Option W} {code : P → Part W} {p : P} {ts : T}
  {h s t z : W} {a : A} {header body raw : String}

theorem resume_iff (read : lexer body = .ok ts) (parsed : parser ts = some p)
    (seed : entry p = some h) (path : Trace (code p) h z) (next : P → Plan W Q R A) :
    VM.Trace exp (VM.start (drive lexer parser entry code next body) s)
      (VM.start (.done a) t) ↔
    VM.Trace exp (VM.start (next p) z) (VM.start (.done a) t) := by
  rw [VM.execution_iff,VM.execution_iff,drive_iff]
  constructor
  · rintro ⟨_,_,_,u,lex,parse,start,run,_,tail⟩
    cases read.symm.trans lex
    cases parsed.symm.trans parse
    cases seed.symm.trans start
    cases run.unique path
    exact tail
  · exact fun tail => ⟨ts,p,h,z,read,parsed,seed,path,path.retains,tail⟩

def Client (lexer : String → JsProof.Result T) (parser : T → Option P)
    (entry : P → Option W) (code : P → Part W)
    (mode : Bool) (src header body : String) (p : P) : Prop :=
  src = script mode (header ++ body) ∧ headerGrammar header = true ∧
  (∃ ts, lexer body = .ok ts ∧ parser ts = some p) ∧
  ∃ h z, entry p = some h ∧ Trace (code p) h z ∧ (code p).seen h z ∧
    (∀ u, Trace (code p) h u ↔ u = z) ∧
    ∀ (Q R A : Type) (exp : Expansion W Q R) (s : W)
      (next : P → Plan W Q R A) (a : A) (t : W),
      VM.Trace exp (VM.start (drive lexer parser entry code next body) s)
        (VM.start (.done a) t) ↔
      VM.Trace exp (VM.start (next p) z) (VM.start (.done a) t)

theorem client (mode : Bool) (bind : raw = header ++ body) (comment : headerOK header = true)
    (read : lexer body = .ok ts) (parsed : parser ts = some p)
    (replay : Replay (entry p) (code p)) :
    Client lexer parser entry code mode (script mode raw) header body p := by
  obtain ⟨h,z,seed,path,seen⟩ := replay
  refine ⟨congrArg (script mode) bind,(headerOK_eq header).symm.trans comment,
    ⟨ts,read,parsed⟩,h,z,seed,path,seen,?_,?_⟩
  · exact fun _ => ⟨fun tr => tr.unique path, fun eq => eq.symm ▸ path⟩
  · intro _ _ _ _ _ next _ _
    exact resume_iff read parsed seed path next

end JsProof.JSCert.Registered.ArraySegment

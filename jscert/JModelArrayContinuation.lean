import JModelArraySource
import FlowClassLinearLift

/-!
Read a program, install its entry heap, run its array operations and
enter an unrestricted continuation on the very same machine. A caller
may inspect both the parsed program and the final heap. The open-system
statement retains permissions. The VM statement specializes to plain
expansion, with no additional permission checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ArraySegment
open Flow Test262
variable {W Q R T P A : Type} {sys : System W Q R} {exp : Expansion W Q R}
  {lexer : String → JsProof.Result T} {parser : T → Option P}
  {entry : P → Option W} {code : P → Part W} {next : P → Plan W Q R A}
  {s t z : W} {a : A} {p : P} {ts : T} {mode : Bool} {src body : String}

def launch (seed : Option W) (x : Part W) (k : Plan W Q R A) : Plan W Q R A :=
  match seed with
  | none => .blocked "unsupported array setup"
  | some h => .write h ((Linear.inject x.code).bind fun _ => k)

theorem launch_iff {seed : Option W} {x : Part W} {k : Plan W Q R A} :
    Runs sys (launch seed x k) s a t ↔
      ∃ h z, seed = some h ∧ Trace x h z ∧ x.seen h z ∧ Runs sys k z a t := by
  cases seed with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,_,bad,_⟩; cases bad
  | some h =>
    rw [launch,Runs.write_iff,Runs.bind_iff]
    constructor
    · rintro ⟨_,u,head,tail⟩
      have tr : Trace x h u := VM.execution_iff.mpr (Linear.inject_iff.mp head)
      exact ⟨h,u,rfl,tr,tr.retains,tail⟩
    · rintro ⟨_,u,eq,tr,_,tail⟩
      cases eq
      exact ⟨(),u,Linear.inject_iff.mpr (VM.execution_iff.mp tr),tail⟩

def drive (lexer : String → JsProof.Result T) (parser : T → Option P)
    (entry : P → Option W) (code : P → Part W) (next : P → Plan W Q R A)
    (body : String) : Plan W Q R A :=
  (decode lexer parser body).bind fun p => launch (entry p) (code p) (next p)

theorem drive_iff :
    Runs sys (drive lexer parser entry code next body) s a t ↔
      ∃ ts p h z, lexer body = .ok ts ∧ parser ts = some p ∧ entry p = some h ∧
        Trace (code p) h z ∧ (code p).seen h z ∧ Runs sys (next p) z a t := by
  rw [drive,Runs.bind_iff]
  constructor
  · rintro ⟨q,u,read,run⟩
    obtain ⟨ts,lex,parsed,_⟩ := decode_iff.mp read
    obtain ⟨h,z,ok⟩ := launch_iff.mp run
    exact ⟨ts,q,h,z,lex,parsed,ok⟩
  · rintro ⟨ts,p,h,z,lex,parsed,rest⟩
    exact ⟨p,s,decode_iff.mpr ⟨ts,lex,parsed,rfl⟩,launch_iff.mpr ⟨h,z,rest⟩⟩

theorem failed_prefix (lex : lexer body = .ok ts) (parsed : parser ts = some p)
    (failed : (entry p >>= (code p).run) = none) :
    ¬ Runs sys (drive lexer parser entry code next body) s a t := by
  intro ok
  obtain ⟨_,_,h,u,read,built,seed,tr,_⟩ := drive_iff.mp ok
  cases lex.symm.trans read
  cases parsed.symm.trans built
  have hit := launched.mp ⟨h,seed,tr⟩
  rw [failed] at hit
  cases hit

theorem source_iff :
    (∃ header body, src = script mode (header ++ body) ∧ headerGrammar header = true ∧
      VM.Trace exp (VM.start (drive lexer parser entry code next body) s)
        (VM.start (.done a) t)) ↔
    ∃ ts p h z, LexedWith lexer mode src ts ∧ parser ts = some p ∧ entry p = some h ∧
      Trace (code p) h z ∧ (code p).seen h z ∧
      VM.Trace exp (VM.start (next p) z) (VM.start (.done a) t) := by
  constructor
  · rintro ⟨header,body,eq,grammar,tr⟩
    obtain ⟨ts,p,h,z,read,parsed,seed,path,observed,tail⟩ :=
      drive_iff.mp (VM.execution_iff.mp tr)
    exact ⟨ts,p,h,z,⟨header,body,eq,(headerOK_eq header).trans grammar,read⟩,
      parsed,seed,path,observed,VM.execution_iff.mpr tail⟩
  · rintro ⟨ts,p,h,z,⟨header,body,eq,head,read⟩,parsed,seed,path,seen,tail⟩
    exact ⟨header,body,eq,(headerOK_eq header).symm.trans head,
      VM.execution_iff.mpr (drive_iff.mpr
        ⟨ts,p,h,z,read,parsed,seed,path,seen,VM.execution_iff.mp tail⟩)⟩

/-- A checked program can return its own AST to a caller. Every other
successful trace with this parse and entry heap has the same final heap. -/
theorem checked_source {valid : P → Bool}
    (from_check : ∀ q, valid q = true → Replay (entry q) (code q))
    (lexed : LexedWith lexer mode src ts) (parsed : parser ts = some p)
    (ok : valid p = true) (exp : Expansion W Q R) (s : W) :
    ∃ header body h z, src = script mode (header ++ body) ∧ headerGrammar header = true ∧
      entry p = some h ∧ (code p).seen h z ∧
      (∀ u, Trace (code p) h u ↔ u = z) ∧
      VM.Trace exp (VM.start (drive lexer parser entry code (fun q => .done q) body) s)
        (VM.start (.done p) z) := by
  obtain ⟨h,z,seed,path,seen⟩ := from_check p ok
  obtain ⟨header,body,eq,head,read⟩ := lexed
  refine ⟨header,body,h,z,eq,(headerOK_eq header).symm.trans head,seed,seen,?_,?_⟩
  · exact fun _ => ⟨fun tr => tr.unique path, fun eq => eq.symm ▸ path⟩
  · exact VM.execution_iff.mpr (drive_iff.mpr ⟨ts,p,h,z,read,parsed,seed,path,seen,.done⟩)

end JsProof.JSCert.Registered.ArraySegment

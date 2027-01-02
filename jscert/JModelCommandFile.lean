import JModelCommands

/-!
One trace reads the body, computes the entry state from the parsed
program and invokes a continuation with that program in the final state.
Witnesses of successful parsing on their own cannot give a file proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Commands
open Flow Test262
variable {T P H L A Q R : Type} {step : H → L → Option H}
  {lexer : String → JsProof.Result T} {parser : T → Option P}
  {init : P → Option H} {items : P → List L} {p : P} {ts : T}
  {body src : String} {mode : Bool} {exp : Expansion H Q R}
  {k : P → Plan H Q R A} {s t h z : H} {a : A}

def load (lexer : String → JsProof.Result T) (parser : T → Option P)
    (init : P → Option H) (items : P → List L) (step : H → L → Option H)
    (body : String) (next : P → Plan H Q R A) : Plan H Q R A :=
  (decode lexer parser body).bind fun q =>
    match init q with
    | none => .blocked "unsupported initialization"
    | some store => .write store ((block step (items q)).bind fun _ => next q)

theorem load_iff :
    VM.Trace exp (VM.start (load lexer parser init items step body k) s)
      (VM.start (.done a) t) ↔
    ∃ ts p h z, lexer body = .ok ts ∧ parser ts = some p ∧ init p = some h ∧
      Trace step h (items p) z ∧
      VM.Trace exp (VM.start (k p) z) (VM.start (.done a) t) := by
  have impl : Implements step (fun u x v => step u x = some v) := Iff.rfl
  rw [VM.execution_iff,load,Runs.bind_iff]
  constructor
  · rintro ⟨q,u,read,more⟩
    obtain ⟨tokens,lexed,parsed,_⟩ := decode_iff.mp read
    cases seed : init q with
    | none => rw [seed] at more; cases more
    | some w =>
      rw [seed] at more
      obtain ⟨⟨⟩,v,first,last⟩ := Runs.bind_iff.mp (Runs.write_iff.mp more)
      exact ⟨tokens,q,w,v,lexed,parsed,seed,
        (trace_iff impl).mpr ((executes impl).mp first),VM.execution_iff.mpr last⟩
  · rintro ⟨tokens,q,w,v,lexed,parsed,seed,path,tail⟩
    refine ⟨q,s,decode_iff.mpr ⟨tokens,lexed,parsed,rfl⟩,?_⟩
    rw [seed]
    exact Runs.write_iff.mpr (Runs.bind_iff.mpr
      ⟨(),v,(executes impl).mpr ((trace_iff impl).mp path),VM.execution_iff.mp tail⟩)

theorem loaded (read : lexer body = .ok ts) (parsed : parser ts = some p)
    (start : init p = some h) (path : Trace step h (items p) z) :
    VM.Trace exp (VM.start (load lexer parser init items step body k) s)
      (VM.start (.done a) t) ↔
    VM.Trace exp (VM.start (k p) z) (VM.start (.done a) t) := by
  rw [load_iff]
  constructor
  · rintro ⟨_,_,_,_,lex,parse,seed,pre,tail⟩
    cases read.symm.trans lex
    cases parsed.symm.trans parse
    cases start.symm.trans seed
    cases pre.unique path
    exact tail
  · exact fun tail => ⟨ts,p,h,z,read,parsed,start,path,tail⟩

def File (lexer : String → JsProof.Result T) (parser : T → Option P)
    (init : P → Option H) (items : P → List L) (step : H → L → Option H)
    (accept : P → Prop) (mode : Bool) (src : String) : Prop :=
  ∃ header body p h z, src = script mode (header ++ body) ∧ headerGrammar header = true ∧
    accept p ∧ init p = some h ∧
    VM.Trace Linear.expansion (VM.start (load lexer parser init items step body Plan.done) h)
      (VM.start (.done p) z)

theorem file_iff {accept : P → Prop} :
    File lexer parser init items step accept mode src ↔
      ∃ ts p, LexedWith lexer mode src ts ∧ parser ts = some p ∧ accept p ∧
        ∃ h z, init p = some h ∧ Trace step h (items p) z := by
  constructor
  · rintro ⟨header,input,q,u,v,same,grammar,ok,seed,trace⟩
    obtain ⟨tokens,_,_,_,lex,parse,start,pre,last⟩ := load_iff.mp trace
    obtain ⟨eq,fin⟩ := Runs.done_iff.mp (VM.execution_iff.mp last)
    cases eq
    exact ⟨tokens,_,⟨header,input,same,(headerOK_eq header).trans grammar,lex⟩,
      parse,ok,_,_,start,pre⟩
  · rintro ⟨tokens,q,⟨header,input,same,head,lex⟩,parse,ok,u,v,seed,trace⟩
    exact ⟨header,input,q,u,v,same,(headerOK_eq header).symm.trans head,ok,seed,
      load_iff.mpr ⟨tokens,q,u,v,lex,parse,seed,trace,VM.execution_iff.mpr .done⟩⟩

end JsProof.JSCert.Registered.Commands

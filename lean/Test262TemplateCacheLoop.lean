import Test262TemplateCacheLoopRead

/-!
Verify all tagged captures, their order, heap effects and the complete
comparison sequence. A single syntactic site survives every execution of
its containing loop, but reparsing through eval creates a distinct site.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateCacheLoop
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (Code Env Arg closure allocated invoke Called invoke_iff)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)

def execute : Program → Option Bool
  | .ordinary code qs => do
    let pair ← row code none initial
    pure (inspect (done pair).heap (two pair) qs)
  | .dynamic s qs => do
    let code ← TemplateCache.scriptText Read.inner s
    let rows ← outer code initial
    pure (inspect (done rows.2).heap (four rows) qs)

def check (p : Program) := decide (execute p = some true)

inductive Effects (strict : Bool) : Program → Prop where
  | ordinary : Executed code none initial pair →
      pair.1.tagArgs.pointer = pair.2.tagArgs.pointer →
      Live (done pair).heap base pair.1.tagArgs.pointer code.parts →
      Seen (done pair).heap (two pair) qs → Effects strict (.ordinary code qs)
  | dynamic : TemplateCache.scriptText Read.inner s = some code →
      TemplateCache.Parsed Read.inner s code →
      EvalResult.Performs (engine 0) true ⟨strict,true⟩ (.primitive (.text s)) initial
        (.normal .undef) (done rows.1) →
      EvalResult.Performs (engine 1) true ⟨strict,true⟩ (.primitive (.text s)) (done rows.1)
        (.normal .undef) (done rows.2) →
      Ran code initial rows →
      rows.1.1.tagArgs.pointer = rows.1.2.tagArgs.pointer →
      TemplateCache.Apart rows.1.2.tagArgs.pointer rows.2.1.tagArgs.pointer →
      rows.2.1.tagArgs.pointer = rows.2.2.tagArgs.pointer →
      Seen (done rows.2).heap (four rows) qs → Effects strict (.dynamic s qs)

theorem check_iff (strict : Bool) : check p = true ↔ Effects strict p := by
  rw [check,decide_eq_true_eq]
  constructor
  · intro ok
    cases p with
    | ordinary l qs =>
      obtain ⟨pair,run,hit⟩ := unpack ok
      have one := (row_iff ready.1).mp run
      exact .ordinary one (one.equal ready.1).1 (one.equal ready.1).2
        (inspect_iff.mp (Option.some.inj hit))
    | dynamic s qs =>
      obtain ⟨code,source,ok⟩ := unpack ok
      obtain ⟨rows,run,hit⟩ := unpack ok
      have both := (outer_iff ready.1).mp run
      obtain ⟨parsed,first,second⟩ := both.evals ready.1 source strict
      obtain ⟨a,b,c⟩ := both.pattern ready.1
      exact .dynamic source parsed first second both a b c (inspect_iff.mp (Option.some.inj hit))
  · intro ok
    cases ok with
    | ordinary one _ _ seen =>
      exact repack ((row_iff ready.1).mpr one) (congrArg some (inspect_iff.mpr seen))
    | dynamic parsed _ _ _ both _ _ _ seen =>
      exact repack parsed (repack ((outer_iff ready.1).mpr both) (congrArg some (inspect_iff.mpr seen)))

def Pass (dynamic strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse dynamic ts = some p ∧ Effects strict p

theorem pass_both {dynamic : Bool} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse dynamic ts = some p)
    (ok : check p = true) (strict : Bool) : Pass dynamic strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff strict).mp ok⟩

theorem replay {dynamic strict src} (ok : Pass dynamic strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse dynamic ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff strict).mpr ok⟩

end JsProof.Test262.TemplateCacheLoop

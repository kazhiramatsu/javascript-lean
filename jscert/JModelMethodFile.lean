import JModelMethodProgram
import JModelPipeline
import Test262MethodTraits
import Test262MethodReadonly

/-!
Carry a source through the same split lexer and method parser as the
original judgment. The VM returns that AST and the post-action heap
for every hook, trial identity, timestamp and allocation counter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.MethodProfile
open Objects Test262 MethodFacts
open Flow (Runs Plan)
variable {h t : Heap Unit} {call : Calls Unit} {now : Values.Number} {start : Nat}
  {helper : Bool} {p : MethodFacts.Program} {trial : ObjectId}
  {exp : Flow.Expansion (Heap Unit) Test262.PropertyComposition.Invocation Unit}
variable {a b body src : String} {strict : Bool}
  {parser : Lex.Tokens → Option MethodFacts.Program}

def launch (a b : String) (parser : Lex.Tokens → Option MethodFacts.Program)
    (helper : Bool) (body : String) (call : Calls Unit) (trial : ObjectId)
    (now : Values.Number) (start : Nat) : Plan (Heap Unit) Test262.PropertyComposition.Invocation Unit MethodFacts.Program :=
  (decode (DataViewNumericScan.lexCut a b) parser body).bind fun q =>
    (program Test262.Properties.standard helper q call trial now start).bind fun _ => .done q

theorem launch_iff {ts : Lex.Tokens}
    (read : DataViewNumericScan.lexCut a b body = .ok ts) (parsed : parser ts = some p) :
    Flow.VM.Trace exp (Flow.VM.start (launch a b parser helper body call trial now start) h)
      (Flow.VM.start (.done p) t) ↔
    Runs (Flow.plain exp) (program Test262.Properties.standard helper p call trial now start) h () t := by
  rw [Flow.VM.execution_iff,launch,Runs.bind_iff]
  constructor
  · rintro ⟨q,u,first,tail⟩
    obtain ⟨tokens,lex,parse,rfl⟩ := decode_iff.mp first
    cases read.symm.trans lex
    cases parsed.symm.trans parse
    obtain ⟨⟨⟩,_,run,done⟩ := Runs.bind_iff.mp tail
    cases done
    exact run
  · exact fun run => ⟨p,h,decode_iff.mpr ⟨ts,read,parsed,rfl⟩,Runs.bind run .done⟩

theorem resume {A : Type} {z : Heap Unit} {out : A}
    (k : MethodFacts.Program → Plan (Heap Unit) Test262.PropertyComposition.Invocation Unit A)
    (path : Flow.VM.Trace exp (Flow.VM.start (launch a b parser helper body call trial now start) h)
      (Flow.VM.start (.done p) t)) :
    Flow.VM.Trace exp (Flow.VM.start ((launch a b parser helper body call trial now start).bind k) h)
      (Flow.VM.start (.done out) z) ↔ Flow.VM.Trace exp (Flow.VM.start (k p) t) (Flow.VM.start (.done out) z) := by
  rw [Flow.VM.execution_iff,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨q,u,first,tail⟩
    obtain ⟨rfl,rfl⟩ := Runs.deterministic first (Flow.VM.execution_iff.mp path)
    exact tail
  · exact fun tail => ⟨_,_,Flow.VM.execution_iff.mp path,tail⟩

def Script (parser : Lex.Tokens → Option MethodFacts.Program)
    (helper strict : Bool) (src : String) : Prop :=
  ∃ a b header body ts p m, src = script strict (header ++ body) ∧
    headerGrammar header = true ∧ DataViewNumericScan.lexCut a b body = .ok ts ∧
    parser ts = some p ∧ resolve Test262.Properties.standard p = some m ∧
    ∀ exp call trial now start h,
      Flow.VM.Trace exp (Flow.VM.start (launch a b parser helper body call trial now start) h)
        (Flow.VM.start (.done p) (after m p.action))

theorem script_iff :
    Script parser helper strict src ↔
      ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict src ts ∧
        parser ts = some p ∧ Verified Test262.Properties.standard helper p := by
  constructor
  · rintro ⟨a,b,header,body,ts,p,m,same,grammar,lex,parse,found,run⟩
    let e : Flow.Expansion (Heap Unit) Test262.PropertyComposition.Invocation Unit := fun _ => .blocked "unused hook"
    exact ⟨a,b,ts,p,⟨header,body,same,(headerOK_eq header).trans grammar,lex⟩,parse,
      (projected (sys:=Flow.plain e)).mpr ⟨m,found,fun call trial now start h =>
        (launch_iff lex parse).mp (run e call trial now start h)⟩⟩
  · rintro ⟨a,b,ts,p,⟨header,body,same,valid,lex⟩,parse,yes,m,bound,_,_,_,length,_,ok⟩
    have found : resolve Test262.Properties.standard p = some m := Constructors.lookup_iff.mpr bound
    exact ⟨a,b,header,body,ts,p,m,same,(headerOK_eq header).symm.trans valid,lex,parse,found,
      fun _ call trial now start _ => (launch_iff lex parse).mpr
        (program_iff.mpr ⟨yes,m,found,length,execute ok call trial now start⟩)⟩

def Ordinary := Script MethodTraits.parse false
def ReadonlyFile := Script MethodReadonly.parse true

theorem file : MethodTraits.Pass strict src ↔ Ordinary strict src := script_iff.symm

theorem readonly_file : MethodReadonly.Pass strict src ↔ ReadonlyFile strict src := script_iff.symm

end JsProof.JSCert.Registered.MethodProfile

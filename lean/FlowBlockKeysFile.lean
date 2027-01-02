import FlowBlockKeysSeries
import FlowBlockKeysInvoke

/-!
Only a nonempty sequence of returned arrays or the completed pair of
capture and comparison loops may reach the last statement. Its normal
undefined value replaces the directive even in strict mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockKeysComposition
open Flow.Linear
open AnnexEvalComposition (Trace then_iff done_iff bind_iff unique)
open Values (Text)
open GeneratorMeta (V num)
open Objects (ObjectId Key)
open EditScripts (Realm)
open ForOf.Lexical (Memory Closure)
open BlockKeys (Entry Input text request method initial)
variable {h t u : Realm} {a i n : Nat} {key : Key} {v : V} {x : Input}
  {m cells : Memory} {ks more : List Text} {fs : List Entry} {input : Text}
  {p : BlockKeys.Program} {strict : Bool}

open BlockKeys (lex parse check mixedKeys)
def body : BlockKeys.Program → Code Realm Unit
  | .props rounds => (run none rounds).bind fun
    | some _ => .done ()
    | none => .blocked "expected at least one array"
  | .captures a b c => (invoke (.mixed a b c)).bind fun _ => .done ()

theorem performed_iff :
    (∃ t, Trace (body p) EditScripts.initial () t) ↔ BlockKeys.Performed p := by
  cases p with
  | props rs =>
    constructor
    · rintro ⟨_,hit⟩
      rw [body,bind_iff] at hit
      obtain ⟨prev,h,called,last⟩ := hit
      cases prev with
      | none => rw [Trace,trace_iff] at last;cases last
      | some i => exact ⟨h,i,run_iff.mp called⟩
    · rintro ⟨h,i,called⟩
      exact ⟨h,bind_iff.mpr ⟨some i,h,run_iff.mpr called,done_iff.mpr ⟨rfl,rfl⟩⟩⟩
  | captures a b c =>
    constructor
    · rintro ⟨_,hit⟩
      rw [body,bind_iff] at hit
      obtain ⟨⟨first,second,m,fs⟩,h,called,_⟩ := hit
      exact ⟨h,m,fs,first,second,invoke_iff.mp called⟩
    · rintro ⟨h,m,fs,first,second,called⟩
      exact ⟨h,bind_iff.mpr ⟨_,h,invoke_iff.mpr called,done_iff.mpr ⟨rfl,rfl⟩⟩⟩

def execute (strict : Bool) (p : BlockKeys.Program) : Code Realm Completions.Scalar :=
  (body p).bind fun _ => .done (BlockKeys.finish strict .undef)

def Effects (strict : Bool) (p : BlockKeys.Program) :=
  ∃ t, Trace (execute strict p) EditScripts.initial .undef t

theorem effects_iff : Effects strict p ↔ BlockKeys.Effects strict p := by
  constructor
  · rintro ⟨t,path⟩
    obtain ⟨u,first,last⟩ := then_iff.mp path
    exact ⟨performed_iff.mp ⟨u,first⟩,(done_iff.mp last).1⟩
  · intro w
    obtain ⟨t,path⟩ := performed_iff.mpr w.body
    exact ⟨t,then_iff.mpr ⟨t,path,done_iff.mpr ⟨w.output,rfl⟩⟩⟩

theorem five {a b c} (ok : Effects strict (.captures a b c)) :
    ∃ h m fs, Trace (invoke (.mixed a b c)) EditScripts.initial (mixedKeys,mixedKeys,m,fs) h ∧
      fs.length = 5 ∧ ForOf.Lexical.invokeList m (fs.map Prod.snd) =
        ForOf.Lexical.answers (mixedKeys.map text) := by
  obtain ⟨h,m,fs,called,len,outputs⟩ := (effects_iff.mp ok).five
  exact ⟨h,m,fs,invoke_iff.mpr called,len,outputs⟩

theorem check_iff (strict p) : check p = true ↔ Effects strict p :=
  (BlockKeys.check_iff strict p).trans effects_iff.symm

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Effects strict p

theorem pass_iff {src} : Pass strict src ↔ BlockKeys.Pass strict src := by
  constructor
  · rintro ⟨ts,p,input,parsed,ok⟩; exact ⟨ts,p,input,parsed,effects_iff.mp ok⟩
  · rintro ⟨ts,p,input,parsed,ok⟩; exact ⟨ts,p,input,parsed,effects_iff.mpr ok⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff strict p).mp ok⟩

theorem replay {src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  BlockKeys.replay (pass_iff.mp ok)

end JsProof.Test262.BlockKeysComposition

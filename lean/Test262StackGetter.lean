import Test262StackGetterRead

/-!
Use separate modes for creating an additional intrinsic environment, checking direct-only receivers and instrumenting a proxy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackGetter
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

open StackProbe (Frame Made make initial depth address object group)
open StackAccess (Render)
open ErrorIdentity (prototypeKey)

open StackNative (Extends noString hasString frameEdit)

def approved (mode : Mode) : Program → Bool
  | .foreign _ _ a f b => decide (mode = .foreign ∧ a = ascii "string" ∧ f = ascii "function" ∧
      b = ascii "string")
  | .plain _ => decide (mode = .plain)
  | .proxy _ _ n => decide (mode = .proxy ∧ n = 1)

def Observed (mode : Mode) (p : Program) :=
  StackAccess.Visible .get ∧
    match p with
    | .foreign x y a f b => mode = .foreign ∧ a = ascii "string" ∧ f = ascii "function" ∧
        b = ascii "string" ∧ Across x y
    | .plain s => mode = .plain ∧ Plain s
    | .proxy x y n => mode = .proxy ∧ n = 1 ∧ Trap.Checked x y

theorem approved_iff : approved mode p = true ↔ Observed mode p := by
  cases p <;> simp only [approved,Observed,decide_eq_true_eq]
  · exact ⟨fun ⟨m,a,f,b⟩ => ⟨StackAccess.visible _,m,a,f,b,across _ _⟩,
      fun ⟨_,m,a,f,b,_⟩ => ⟨m,a,f,b⟩⟩
  · exact ⟨fun m => ⟨StackAccess.visible _,m,plain _⟩,fun q => q.2.1⟩
  · exact ⟨fun ⟨m,n⟩ => ⟨StackAccess.visible _,m,n,Trap.checked _ _⟩,
      fun ⟨_,m,n,_⟩ => ⟨m,n⟩⟩

def Pass (mode : Mode) (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed mode p

theorem verified {raw header body : String} {ts p mode}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved mode p = true) (strict : Bool) :
    Pass mode strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass mode strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved mode p = true := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,approved_iff.mpr run⟩

end JsProof.Test262.StackGetter

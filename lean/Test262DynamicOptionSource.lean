import Test262DynamicOptionProxyRead

/-!
Consume the complete source through the shared Script scanner. In this grammar strict mode affects only the sloppy yield binding. The unqualified await binding belongs to a non-async Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Load.Read
open JsProof.Test262.Runtime (Tokens)

def script (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.word "import",_⟩ :: _ => plain ts
  | ⟨.lp,_⟩ :: _ => awaiting ts
  | ⟨.word "function",_⟩ :: _ => awaitName ts
  | ⟨.word "var",_⟩ :: _ => proxy ts <|> yielding ts <|> initializerLoop ts <|> yieldName ts
  | ⟨.word "Promise",_⟩ :: _ => pair ts
  | _ => none

def decode (source : String) : Option Program := Scan.tokenize false source >>= script

structure Parsed (strict : Bool) (source : String) (p : Program) : Prop where
  whole : ∃ ts, Scan.tokenize strict source = some ts ∧ Scan.Scanned true (bytes source) ts ∧
    script ts = some p
  identifiers : p.form.allowed strict = true

theorem parsed {strict source p} (ok : decode source = some p) (valid : p.form.allowed strict) :
    Parsed strict source p := by
  obtain ⟨ts,scanned,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  exact ⟨⟨ts,(Scan.same strict source).trans scanned,Scan.scanned scanned,ok⟩,valid⟩

theorem weak {source p} (h : Parsed true source p) : ∀ strict, Parsed strict source p := by
  intro strict
  obtain ⟨ts,tokens,_,code⟩ := h.whole
  have next : Scan.tokenize strict source = some ts :=
    (Scan.same strict source).trans ((Scan.same true source).symm.trans tokens)
  refine ⟨⟨ts,next,Scan.scanned next,code⟩,?_⟩
  cases strict with
  | false => cases p.form <;> rfl
  | true => exact h.identifiers

theorem no_strict_yield {source path value} :
    ¬ Parsed true source ⟨.yieldName,path,value⟩ := fun h => by
  have bad := h.identifiers
  cases bad

end JsProof.Test262.DynamicOption.Load.Read

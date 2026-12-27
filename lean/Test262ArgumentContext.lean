import Test262ArgumentContextRules
import Test262ArgumentContextSlots

/-! Tie inner strict parse failures or both phases of a mutating
Script to the complete effective source in the required mode. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentContexts
open Objects DescriptorScripts

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith SearchScripts.lexAll strict effective ts ∧
    parseProgram ts = some p ∧ Completes strict helper p

theorem pass {src header body : String} {ts : Lex.Tokens} {p : Option Program}
    {m : Modes} {helper : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : SearchScripts.lexAll body = .ok ts) (parsed : parseProgram ts = p)
    (evaluated : p.any (check m helper) = true) (strict : Bool) (required : m.includes strict = true) :
    Pass helper strict (script strict src) := by
  cases p with
  | none => cases evaluated
  | some actual =>
    exact ⟨ts,actual,lexedWith SearchScripts.lexAll bind comment tokenized strict,parsed,
      sound (p := actual) (m := m) (helper := helper) evaluated strict required⟩

theorem Executed.creation {p : RootCase} {strict : Bool} {t : Store} (ok : Executed strict p t) :
    ∃ base h vs entry, Sequence strict true (initial p.bindings) p.bindings base ∧
      p.mutate base = some h ∧ p.values.mapM scalarValue = some vs ∧
      entry = capture strict p.result vs h ∧
      (∀ j o, h.node j = some o → entry.node j = some o) ∧
      (∃ a, entry.node h.nodes.length = some a ∧
        a.own Assign.lengthKey = some (Arguments.size vs.length)) ∧
      Sequence strict true entry p.observations t := by
  obtain ⟨_,base,h,vs,before,edited,args,_,after⟩ := ok
  exact ⟨base,h,vs,_,before,edited,args,rfl,
    fun _ _ node => creation_frame node strict p.result vs,
    shadow_length strict p.result vs h,after⟩

end JsProof.Test262.ArgumentContexts

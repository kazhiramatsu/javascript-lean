import Test262UriHooksRead

/-!
Full source correspondence plus the unique conversion result, callback trace and allocation count for each fresh rebinding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriHooks
open JsProof.Values JsProof.Objects
open UriBinding (Native)
open ArrayPrimitive (Call Memory EventLog objectId Answer valueFn stringFn record)
open GeneratorMeta (V)
def Pass (strict : Bool) (source : String) :=
  ∃ ts a, LexedWith lex strict source ts ∧ parse ts = some a ∧ Effects a

theorem verified {raw header body : String} {ts a}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some a)
    (ok : approved a = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,a,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts a, LexedWith lex strict source ts ∧ parse ts = some a ∧ approved a = true := by
  obtain ⟨ts,a,lexed,read,effects⟩ := ok
  exact ⟨ts,a,lexed,read,approved_iff.mpr effects⟩


theorem Pass.traces (ok : Pass strict source) :
    ∃ ts a, LexedWith lex strict source ts ∧ parse ts = some a ∧
      ∀ q ∈ a.trials, ∃ (c : Objects.Completion Text) (h : Memory), Holds q.kind q.claim c ∧
        h.extra = order q.methods ∧ h.nodes.length = (initial q.methods).nodes.length + allocated q.methods ∧
        ∀ out, Converts q.methods out ↔ out = (c,h) := by
  obtain ⟨ts,a,lexed,read,_,runs⟩ := ok
  refine ⟨ts,a,lexed,read,?_⟩
  intro q mem
  obtain ⟨_,c,h,run,logged,size,result⟩ := runs q mem
  refine ⟨c,h,result,logged,size,?_⟩
  intro out
  exact ⟨fun other => other.unique run,fun eq => eq.symm ▸ run⟩

end JsProof.Test262.UriHooks

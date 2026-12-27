import Test262AsyncWithMaskFacts
import Test262AsyncWithMaskRead

/-!
Source-bound noStrict claims. The final global object still owns the same v property, the lexical count is six, and all comparisons are accounted for in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncWithMask
open GeneratorMeta (num)

def Pass (asyn : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll false effective ts ∧ parse ts = some p ∧
    p.form.asynchronous = asyn ∧ run p.form = some (required p) ∧
    p.expected = observations p.form.nested (num 1) (num 10) (num 20) ∧
    p.callCount = 1 ∧ p.count = 6

theorem pass {src header body : String} {ts : Tokens} {p : Program} {asyn}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : check asyn p = true) : Pass asyn (script false src) := by
  obtain ⟨a,r⟩ := check_iff.mp ok
  exact ⟨ts,p,lexedWith lexAll bind comment tokens false,read,a,r,equal_observations.mp r⟩

theorem Pass.replay {asyn source} (h : Pass asyn source) :
    ∃ ts p, LexedWith lexAll false source ts ∧ parse ts = some p ∧ check asyn p = true := by
  obtain ⟨ts,p,lex,read,a,r,_⟩ := h
  exact ⟨ts,p,lex,read,check_iff.mpr ⟨a,r⟩⟩

theorem Pass.post {asyn source} (h : Pass asyn source) :
    ∃ ts p, LexedWith lexAll false source ts ∧ parse ts = some p ∧
      p.form.asynchronous = asyn ∧ p.expected.length = (if p.form.nested then 6 else 4) ∧
      scriptBody p.form.nested (num 1) (num 10) (num 20) 0 =
        some (heap true (num 1) none 6,p.expected) ∧
      run p.form = some (before p.form.generator ++ p.expected.map Event.same ++
        finalEvents asyn 1 6) := by
  obtain ⟨ts,p,lex,read,a,r,values,calls,count⟩ := h
  have seen : check asyn p = true := check_iff.mpr ⟨a,r⟩
  refine ⟨ts,p,lex,read,a,check_count seen,?_,?_⟩
  · rw [values]
    exact six_increments _ _ _ _ _
  · rw [r,required,a,calls,count]

theorem Pass.async_done {source} (h : Pass true source) :
    ∃ ts p w, LexedWith lexAll false source ts ∧ parse ts = some p ∧
      subscribe p.form.generator = some w ∧
      w.queue = [(.checkCalls,fulfilled p.form.generator)] ∧
      w.lookup 1 = some (.pending [.finish]) ∧
      drain p.form.generator 1 w = some [.checkedCalls 1,.done] ∧
      run p.form = some (before p.form.generator ++ p.expected.map Event.same ++
        [.checkedCount 6,.checkedCalls 1,.done]) := by
  obtain ⟨ts,p,lex,read,_,_,_,ran⟩ := h.post
  obtain ⟨w,subscription,_,queued,pending,complete⟩ := deferred p.form.generator
  exact ⟨ts,p,w,lex,read,subscription,queued,pending,complete 1,ran⟩

end JsProof.Test262.AsyncWithMask

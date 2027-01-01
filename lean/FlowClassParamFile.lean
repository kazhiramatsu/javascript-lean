import FlowClassParamDelivery

/-! A call restores the caller's scope, retaining initializers, body
    updates and assertion order. Both directions apply to any parsed program. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.Defaults.ParameterFlow
open Flow.Linear (effect sequence fetch insist emit machine)
open Flow.Linear.Query (Reads)
open Flow (Runs)

def compile (p : Program) : Code (List Event) :=
  (launch p).bind fun l =>
  (deliver p l).bind fun first =>
  (posts p p.post).bind fun last => .done (first ++ last)

def Traced (p : Program) (es : List Event) (t : Env) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile p) (outer p.setup))
    (Flow.VM.start (.done es) t)

theorem traced_iff {p es t} :
    Traced p es t ↔
    ∃ l first gs last, Started p l ∧ Delivered p l first gs ∧
      Checked p gs p.post last ∧ es = first ++ last ∧ outer gs = t := by
  rw [Traced,Flow.VM.execution_iff,compile,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨l,start,init,tail⟩
    obtain ⟨startProof,rfl⟩ := launch_iff.mp init
    obtain ⟨first,mid,done,check⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨gs,delivered,rfl⟩ := delivered_iff.mp done
    obtain ⟨last,final,checked,stop⟩ := Flow.Runs.bind_iff.mp check
    obtain ⟨verified,eq⟩ := checked_iff.mp checked
    cases stop
    exact ⟨_,_,_,_,startProof,delivered,verified,rfl,eq⟩
  · rintro ⟨l,first,gs,last,h,d,c,rfl,rfl⟩
    exact ⟨_,_,launch_iff.mpr ⟨h,rfl⟩,Flow.Runs.bind_iff.mpr
      ⟨_,_,delivered_iff.mpr ⟨gs,d,rfl⟩,Flow.Runs.bind_iff.mpr
      ⟨_,_,checked_iff.mpr ⟨c,rfl⟩,.done⟩⟩⟩

theorem completes_iff {p es} : (∃ t, Traced p es t) ↔ Completes p es := by
  constructor
  · rintro ⟨_,trace⟩
    obtain ⟨l,a,gs,b,start,done,checked,eq,_⟩ := traced_iff.mp trace
    exact ⟨l,a,gs,b,start,done,checked,eq⟩
  · rintro ⟨l,a,gs,b,start,done,checked,eq⟩
    exact ⟨outer gs,traced_iff.mpr ⟨l,a,gs,b,start,done,checked,eq,rfl⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header body ts p, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ Runtime.Lex.Scanned false false (bytes body) ts ∧
    parse ts = some p ∧ p.globalNames.Nodup ∧ (p.params.map Formal.name).Nodup ∧
    p.post ≠ [] ∧ ∃ es t, Traced p es t

theorem pass_iff {strict effective} : Pass strict effective ↔ Defaults.Pass strict effective := by
  constructor
  · rintro ⟨h,b,ts,p,s,c,l,r,n,m,bound,es,t,trace⟩
    exact ⟨h,b,ts,p,s,c,l,r,n,m,bound,es,completes_iff.mp ⟨t,trace⟩⟩
  · rintro ⟨h,b,ts,p,s,c,l,r,n,m,bound,es,done⟩
    exact ⟨h,b,ts,p,s,c,l,r,n,m,bound,es,completes_iff.mpr done⟩

end JsProof.Test262.Defaults.ParameterFlow

import FlowConstructionPath

/-! A constructor body can see a different new.target on every invocation.
The ordinary call contract supplies its input obligation. A constructor
postcondition requires a proof about the actual constructor body. -/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.Construction
open Objects.BoundForward (baseResult)

variable {m : Module} {s t u : World} {sys : Machine} {cs : Contracts}
  {i fresh nt : Nat} {args : List Val} {out : Reply} {fn : Decl} {c : Contract}
  {params : List String} {captured : List Frame} {body : Action Val}

theorem enter_iff :
    Runs sys (enter fresh nt params args captured body) s out t ↔
      ∃ v, Runs sys body (start s.heap fresh nt params args captured) out v ∧
        t = {s with heap := v.heap} := by
  rw [enter,Runs.read_iff,Runs.write_iff,Runs.bind_iff]
  constructor
  · rintro ⟨o,v,ran,rest⟩
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp (Runs.write_iff.mp (Runs.read_iff.mp rest))
    exact ⟨v,ran,rfl⟩
  · rintro ⟨v,ran,rfl⟩
    exact ⟨_,_,ran,.read (.write .done)⟩

theorem static_iff (found : Module.functionAt m i = some fn)
    (listed : contractAt cs i = some c) (named : c.name = fn.name) :
    Runs (guarded m cs) (.send (.enterNew i fresh nt args)) s out t ↔
    c.pre s.heap (.object fresh) args ∧
      ∃ v, Runs (guarded m cs) (Act.finishCall (execList m fn.body))
        (start s.heap fresh nt fn.params args []) out v ∧ t = {s with heap := v.heap} := by
  rw [Runs.send_iff]
  refine and_congr (permit_new_iff (nt := nt) found listed named) ?_
  change Runs _ (initializeBody m i fresh nt args) _ _ _ ↔ _
  rw [initializeBody,found]
  exact enter_iff

theorem ordinary_iff {f : Closure} (dynamic : Module.callableAt m i = none)
    (found : closureAt s.heap i = some f) (ordinary : f.mode = .ordinary) :
    Runs (guarded m cs) (.send (.enterNew i fresh nt args)) s out t ↔
      ∃ v, Runs (guarded m cs) (Act.finishCall (execList m f.body))
        (start s.heap fresh nt f.params args f.frames) out v ∧ t = {s with heap := v.heap} := by
  obtain ⟨missing,native⟩ := Module.dynamic dynamic
  rw [Runs.send_iff]
  change permit m cs (.enterNew i fresh nt args) s ∧
    Runs (guarded m cs) (expand m (.enterNew i fresh nt args)) s out t ↔ _
  rw [permit,missing,and_iff_right trivial,expand,initializeBody,missing]
  dsimp only
  rw [Runs.read_iff,native,found]
  dsimp only
  rw [ordinary]
  exact enter_iff

def finish (fresh : Nat) : Reply → Reply
  | .ok v => .ok (.object (baseResult fresh v))
  | .error e => .error e

theorem call_iff {r : Route} :
    Runs sys (call r args fresh) s out t ↔
      ∃ o, Runs sys (.send (.enterNew r.body fresh r.newTarget (r.prefixArgs ++ args))) s o t ∧
        out = finish fresh o := by
  rw [call,Act.bind,Runs.bind_iff]
  constructor
  · rintro ⟨o,v,ran,rest⟩
    cases o <;> obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp rest <;> exact ⟨_,ran,rfl⟩
  · rintro ⟨o,ran,rfl⟩
    exact ⟨o,t,ran,by cases o <;> exact .done⟩

theorem call_static_iff {r : Route} (found : Module.functionAt m r.body = some fn)
    (listed : contractAt cs r.body = some c) (named : c.name = fn.name) :
    Runs (guarded m cs) (call r args fresh) s out t ↔
      c.pre s.heap (.object fresh) (r.prefixArgs ++ args) ∧
        ∃ o v, Runs (guarded m cs) (Act.finishCall (execList m fn.body))
          (start s.heap fresh r.newTarget fn.params (r.prefixArgs ++ args) []) o v ∧
          t = {s with heap := v.heap} ∧ out = finish fresh o := by
  rw [call_iff]
  constructor
  · rintro ⟨o,ran,result⟩
    obtain ⟨pre,v,exec,eq⟩ := (static_iff found listed named).mp ran
    exact ⟨pre,o,v,exec,eq,result⟩
  · rintro ⟨pre,o,v,exec,eq,result⟩
    exact ⟨o,(static_iff found listed named).mpr ⟨pre,v,exec,eq⟩,result⟩

/-- A reusable specification for the base constructor body. The precondition
receives the heap after allocation, the fresh receiver and the redirected
new target. Its postcondition sees the result after base return selection. -/
structure Spec where
  pre : Heap → Nat → Nat → List Val → Prop
  post : Heap → Nat → Nat → List Val → Reply → Heap → Prop

def Meets (m : Module) (cs : Contracts) (i : Nat) (d : Spec) : Prop :=
  ∀ s fresh nt args, d.pre s.heap fresh nt args →
    wp (guarded m cs) (.send (.enterNew i fresh nt args))
      (fun o t => d.post s.heap fresh nt args (finish fresh o) t.heap ∧
        t.frames = s.frames ∧ t.receiver = s.receiver) s

theorem Meets.static {d : Spec} (found : Module.functionAt m i = some fn)
    (listed : contractAt cs i = some c) (named : c.name = fn.name)
    (proof : ∀ h j k xs, d.pre h j k xs →
      c.pre h (.object j) xs ∧ wp (guarded m cs) (Act.finishCall (execList m fn.body))
        (fun o t => d.post h j k xs (finish j o) t.heap) (start h j k fn.params xs [])) :
    Meets m cs i d := by
  intro w j k xs pre
  obtain ⟨allowed,o,v,ran,post⟩ := proof _ _ _ _ pre
  exact ⟨o,{w with heap := v.heap},
    (static_iff found listed named).mpr ⟨allowed,v,ran,rfl⟩,post,rfl,rfl⟩

theorem Meets.apply {d : Spec} {r : Route} (h : Meets m cs r.body d)
    (pre : d.pre s.heap fresh r.newTarget (r.prefixArgs ++ args)) :
    wp (guarded m cs) (call r args fresh)
      (fun o t => d.post s.heap fresh r.newTarget (r.prefixArgs ++ args) o t.heap ∧
        t.frames = s.frames ∧ t.receiver = s.receiver) s := by
  obtain ⟨o,v,ran,post⟩ := h s _ _ _ pre
  exact ⟨_,_,call_iff.mpr ⟨_,ran,rfl⟩,post⟩

end JsProof.Flow.Construction

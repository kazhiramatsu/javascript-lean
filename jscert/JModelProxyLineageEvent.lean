import JModelProxyLineageWalk

/-! The single observed trap event belongs to one actual method
trace. All earlier and later prototype queries contribute no events. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyHierarchy
open Objects (ObjectId)
open Test262.ProxyPrototype (Action World Event Response called)
open Test262.ProxyPrototype.LinkFlow (Code Finished)
open Test262.ProxyLineage (Prepared Walked prepare Verified)
open Test262.GeneratorMeta (flag)
open Flow.Linear (machine sequence)
open Flow (Runs)
variable {s t : World} {a : Prepared} {i goal n : Nat}
variable {hops : List Hop} {out : Action}

theorem silent {e : Event} (only : log hops = [e]) :
    ∃ pre h post, hops = pre ++ h :: post ∧
      log pre = [] ∧ h.events = [e] ∧ log post = [] := by
  induction hops with
  | nil => cases only
  | cons h rest ih =>
    rw [log] at only
    cases head : h.events with
    | nil =>
      rw [head,List.nil_append] at only
      obtain ⟨pre,f,post,eq,empty,one,tail⟩ := ih only
      exact ⟨h::pre,f,post,by rw [eq,List.cons_append],
        by rw [log,head,empty]; rfl,one,tail⟩
    | cons a xs =>
      rw [head,List.cons_append] at only
      obtain ⟨rfl,empty⟩ := List.cons.inj only
      cases xs with
      | nil => exact ⟨[],h,rest,rfl,rfl,head,empty⟩
      | cons => cases empty

theorem inside (pre post : List Hop) (h : Hop) : h ∈ pre ++ h::post := by
  induction pre with
  | nil => exact .head _
  | cons x _ ih => exact .tail x ih

def Marked (hops : List Hop) (e : Event) :=
  ∃ pre h post, hops = pre ++ h :: post ∧ h.runs ∧
    log pre = [] ∧ h.events = [e] ∧ log post = []

theorem marked {e} (path : Chain goal n s i out hops) (matchLog : out.2.1 = [e]) :
    Marked hops e := by
  obtain ⟨pre,h,post,eq,empty,one,last⟩ := silent ((events path).trans matchLog)
  exact ⟨pre,h,post,eq,calls path h (by rw [eq];exact inside _ _ _),empty,one,last⟩

end JsProof.JSCert.Registered.ProxyHierarchy

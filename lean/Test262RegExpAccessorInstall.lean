import Test262RegExpAccessorDefine

/-! In the inline form the Object.defineProperty callee is resolved
before its first argument allocates the empty object. In the statement
form the target was bound before resolution. Both routes are accounted
for since a fresh allocation leaves this method lookup unchanged. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.RegExpAccessor
open Objects
open RegExpFlagError (initial)
open RegExpMatch (Resolved resolved)
open RegExpAttributes (method)
open StringScripts (World proto)

def install : Methods → World → List Definition → Option (Methods × World)
  | ms,h,[] => some (ms,h)
  | ms,h,d :: ds => do
    let (next,t) ← define ms h d
    install next t ds

inductive Installed : Methods → World → List Definition → Methods → World → Prop where
  | done : Installed ms h [] ms h
  | thenDo : Defined ms h d next t → Installed next t ds later u →
      Installed ms h (d :: ds) later u

theorem installed (ok : install ms h ds = some (later,u)) : Installed ms h ds later u := by
  induction ds generalizing ms h with
  | nil => cases ok;exact .done
  | cons d ds ih =>
    obtain ⟨⟨next,t⟩,entered,tail⟩ := Assign.bind_some_iff.mp ok
    exact .thenDo (defined entered) (ih tail)

structure Setup (ds : List Definition) (ms : Methods) (h : World) : Prop where
  customCtor : initial.node RegExpFlagError.ctor = some RegExpFlagError.custom
  customOrigin : initial.node RegExpFlagError.prototype = some RegExpFlagError.origin
  inline : Resolved initial method
  allocated : initial.allocate (proto 0) = (receiver,first.2)
  fresh : initial.node receiver = none
  standalone : Resolved first.2 method
  all : Installed [] first.2 ds ms h

theorem setup (ok : install [] first.2 ds = some (ms,h)) : Setup ds ms h :=
  ⟨RegExpFlagError.installed.2.2.1,RegExpFlagError.installed.2.2.2,
    resolved rfl,rfl,initial.allocate_fresh (proto 0),resolved rfl,installed ok⟩

theorem Defined.wrote (ok : Defined ms h d next u) :
    ∃ attr id t desc before prior after,
      Allocated h attr id t ∧ lookup next id = some d.throws ∧
      Properties.toDescriptor (hooks next) t 3 (.object attr) = some (.normal desc,before) ∧
      desc.valid = true ∧ before.node receiver = some prior ∧
      Properties.Applied prior d.site.key desc after ∧ u.node receiver = some after ∧
      u = before.setNode receiver after := by
  obtain ⟨a,g,t,alloc,_,found,ok⟩ := ok.step
  obtain ⟨desc,old,prior,after,details⟩ := Properties.successful_definition ok
  exact ⟨a,g,t,desc,old,prior,after,alloc,found,details⟩

end JsProof.Test262.RegExpAccessor

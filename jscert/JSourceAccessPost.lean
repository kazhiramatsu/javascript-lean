import JSourceAccessGet

/-! Combine assignment with an ordinary GetValue in its resulting
    store. The existence witness prevents a missing old derivation
    from serving as evidence of agreement. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open JsProof.Test262

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {j : StringWrite} {mode enabled : Bool}
  {out : E .t_out} {l : T}

open Objects (Calls)
open JsProof.Test262.BoxedBrand (freshId)

def StringAccess.Reads (p : StringAccess) (cfg : Input) (mode enabled : Bool)
    (x : Datum) : Prop :=
  let post := p.job.after enabled
  let h := p.job.world enabled
  (∀ call : Calls BoxedBrand.State, ∀ receiver outcome,
    Objects.Get call h freshId (.string p.job.word) receiver 3 outcome ↔
    outcome = (.normal (.primitive x),h)) ∧
  (∀ reply, p.get cfg mode enabled reply ↔
    reply.val = answer post.val (.val (.primitive x))) ∧
  p.get cfg mode enabled (F.ret_2 post (StringPut.item (.primitive x)))

theorem StringAccess.reads (p : StringAccess) {x : Datum}
    (seen : StringGet.Observes cfg (p.job.after enabled) (p.environment mode)
      p.job.ptr p.job.word (.primitive x)) (ok : p.support enabled = true) :
    p.Reads cfg mode enabled x := by
  obtain ⟨y,modern,all,has⟩ := p.reuse cfg mode ok
  obtain ⟨valid,o,run,done⟩ := seen
  obtain ⟨z,_,getter⟩ := StringGet.all_results (p:=p.job.setup enabled)
    (StringReject.created p.job.valid p.job.size) (p.job.layout enabled) p.job.name
    (fun _ => p.job.licensed) cfg (p.environment mode)
  have eq : z = x := Objects.Value.primitive.inj
    (StringGet.determined (((getter o).mp run).symm.trans done)).2
  have old := (p.support_iff (cfg:=cfg) (p.environment mode)).mp ok
  have chosen := (PropertyRef.get_iff (p.reference mode) (k:=p.job.key)
    (p.job.layout enabled).addressEq rfl (p.job.layout enabled).state.clean
    (StringPut.value (.primitive z)) (fun result => (old result).trans (getter result))).mp has
  have answer := PropertyRef.return_eq (p.job.layout enabled).state.clean
    (StringPut.value (.primitive y))
  have same : y = z := Objects.Value.primitive.inj
    (T.val.inj (pair_args (T.node.inj (answer.symm.trans chosen)).2).2)
  rw [←eq,←same]
  exact ⟨modern,all,has⟩

theorem StringAccess.fresh (p : StringAccess) (project : Projects (Execution.Derives cfg))
    (run : p.Run cfg mode true out) :
    out.val = normalOut p.job.commit.val (.val (.primitive p.job.value)) ∧
    p.Reads cfg mode true p.job.value := by
  refine ⟨?_,p.reads ?_ rfl⟩
  · rw [((p.run_iff project).mp run).2]
    exact StringRef.normal_value p.job (.inl rfl)
  · have result := (StringGet.completed (p.job.layout true) (.primitive p.job.value))
    exact ⟨p.job.name,_,((StringAdd.after p.job.heap p.job.name p.job.value cfg
      (p.environment mode)).2 _).mpr result,result⟩

theorem StringAccess.ignored (p : StringAccess) (project : Projects (Execution.Derives cfg))
    {i : Nat} (key : p.job.word = ByteIndex.digits i) (inside : i < p.job.text.length)
    (small : i < 2147483648) :
    let out := StringRef.exit p.job false false
    p.Run cfg false false out ∧ p.Old cfg false out ∧
    out.val = normalOut p.job.before.val (.val (.primitive p.job.value)) ∧
    p.Reads cfg false false (.text [p.job.text[i]]) := by
  intro out
  have present := StringRef.index p.job key inside
  have earlier : p.job.prior = some (some (Objects.StringIndex.data p.job.text[i])) := by
    rw [StringWrite.prior,key]
    exact StringPut.prior p.job.size inside small
  have support : p.support false = true :=
    (StringWrite.stable_iff p.job.size).mpr (show p.job.prior = some p.job.current by
      rw [present]; exact earlier)
  refine ⟨(p.run_iff project).mpr ⟨by rw [present]; rfl,rfl⟩,
    (p.old_iff project).mpr ⟨_,earlier,rfl⟩,StringRef.normal_value p.job (.inr rfl),
    p.reads ?_ support⟩
  apply (StringGet.observes p.job.heap p.job.name (fun _ => p.job.licensed)).mpr
  change UniqueGet.Yields p.job.current _
  rw [present]
  exact .data

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringAccess.reads
#print axioms JsProof.JSCert.Source.StringAccess.fresh
#print axioms JsProof.JSCert.Source.StringAccess.ignored

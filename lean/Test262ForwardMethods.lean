import Test262Forward
import Test262ArgumentsMethods

/-! The expanded argument record has an independent callee and iterator.
Neither installation touches the observable indices or the length key. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ForwardScripts
open Objects ArgumentScripts

variable {strict : Bool} {h : Realm} {p : ArgumentScripts.Program} {first : Frame}

theorem Started.methods (ok : Started strict h p first) :
    ∃ vs f iter, ∃ stored : Objects.Object, p.args.mapM DescriptorScripts.scalarValue = some vs ∧ f ≠ iter ∧
      first.heap.node first.id = some stored ∧
      stored.own calleeKey = some (calleeDescriptor strict f) ∧
      stored.own (.symbol 0) = some (.data (.object iter) true false true) ∧
      ∀ key, key ≠ calleeKey → key ≠ .symbol 0 →
        stored.own key = (ArrayCallback.argumentRecord ArrayScripts.objectProto vs).own key := by
  obtain ⟨vs,i,a,values,made,rfl⟩ := ok
  obtain ⟨_,_,own,_⟩ := DescriptorScripts.fresh_arguments _ _ made
  obtain ⟨f,iter,stored,diff,node,callee,iterator,other⟩ := setup_properties own strict p vs
  exact ⟨vs,f,iter,stored,values,diff,node,callee,iterator,other⟩

theorem Forwarded.methods {functions : FrameScripts.Table} {w : Wrapper}
    {v : V} {t : Realm} (ok : Forwarded strict functions h w v t) :
    ∃ first m vs f iter, ∃ stored : Objects.Object,
      Started strict (install h w) w.activation first ∧
      Steps strict false first w.activation.body m ∧ first.id = m.id ∧
      w.activation.args.mapM DescriptorScripts.scalarValue = some vs ∧ f ≠ iter ∧
      first.heap.node m.id = some stored ∧
      stored.own calleeKey = some (calleeDescriptor strict f) ∧
      stored.own (.symbol 0) = some (.data (.object iter) true false true) ∧
      ∀ key, key ≠ calleeKey → key ≠ .symbol 0 →
        stored.own key = (ArrayCallback.argumentRecord ArrayScripts.objectProto vs).own key := by
  obtain ⟨first,m,_,_,_,_,began,steps,same,_⟩ := ok.transfer
  obtain ⟨vs,f,iter,stored,values,diff,node,props⟩ := began.methods
  exact ⟨first,m,vs,f,iter,stored,began,steps,same.symm,values,diff,by rw [same]; exact node,props⟩

end JsProof.Test262.ForwardScripts

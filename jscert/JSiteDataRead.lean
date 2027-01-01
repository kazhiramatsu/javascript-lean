import JSiteDataResult
import JCounterExamples

/-!
The data branch of [[Get]] reads a completed descriptor. The reply
type's heap link check is weaker than the ES5 domain for a value.
An externally supplied intermediate input can expose that difference.
-/
namespace JsProof.JSCert.Typed.Invariant.PropertyRead
open Concrete Total Total.Heap ReferenceCases
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {s : State} {c : Typed.Context} {v : Objects.Value}

def descriptor (v : Objects.Value) : E .t_attributes_data := ⟨.attr (.fresh v),.data v true true true⟩
def reply (s : State) (v : Objects.Value) := F.dret_2 s (F.attributes_data_of_1 (descriptor v))
def recv : E .t_value := F.true_0
def control (s : State) (v : Objects.Value) := F.spec_object_get_2_2 recv (reply s v)
def returned (s : State) (v : Objects.Value) := finish s (F.attributes_data_value_1 (descriptor v))
def read (s : State) (c : Typed.Context) (v : Objects.Value) : Judgment :=
  .expr s c (control s v) (returned s v)

theorem reply_eq (hs : StateOK s.val) (v : Objects.Value) :
    (reply s v).val = .node "specret_val" [s.val,.attr (.fresh v)] := by
  change op {} "dret" [s.val,op {} "full_descriptor_some"
    [op {} "attributes_data_of" [.attr (.fresh v)]]] = _
  have cast : op {} "attributes_data_of" [.attr (.fresh v)] = .attr (.fresh v) :=
    compute_eq (k:="attributes_data_of") (xs:=[.attr (.fresh v)]) r100 (by simp [T.ok]) rfl
  have someDesc : op {} "full_descriptor_some" [.attr (.fresh v)] = .attr (.fresh v) :=
    compute_eq (k:="full_descriptor_some") (xs:=[.attr (.fresh v)]) r287 (by simp [T.ok]) rfl
  rw [cast,someDesc]
  exact compute_eq (k:="dret") (xs:=[s.val,.attr (.fresh v)]) r175 (by simp [T.ok,hs.clean]) rfl

theorem recv_eq : recv.val = flag true := flagValue true

theorem control_eq (hs : StateOK s.val) (v : Objects.Value) :
    (control s v).val =
      .node "spec_object_get_2" [flag true,.node "specret_val" [s.val,.attr (.fresh v)]] := by
  change op {} "spec_object_get_2" [recv.val,(reply s v).val] = _
  rw [recv_eq,reply_eq hs]
  exact node_eq (k:="spec_object_get_2")
    (xs:=[flag true,.node "specret_val" [s.val,.attr (.fresh v)]]) r830 (by simp [flag,T.ok,hs.clean])

theorem admitted (hs : StateOK s.val) (hc : Context s.val c.val) (live : LiveValue s.val v) :
    InputOK (read s c v) := by
  change At s.val c.val .t_ext_expr (control s v).val
  apply entered hs hc
  rw [control_eq hs]
  exact .node (.group26 .spec_object_get_2_2) r830
    (.args (.answer (.value (.primitive (.boolean true))))
      (.args (.reply (.returned hs (.own live)) (Later.refl _)) .noArgs))

theorem execution (cfg : Input) (s : State) (c : Typed.Context) (v : Objects.Value) :
    Execution.Derives cfg (read s c v) :=
  Execution.Derives.red_spec_object_get_2_data s s c recv (descriptor v) _ rfl

theorem returned_eq (hs : StateOK s.val) (v : Objects.Value) :
    (returned s v).val = .node "out_ter" [s.val,result "normal" (.val v)] := by
  apply rawFinish s hs.clean _ v
  exact compute_eq (k:="attributes_data_value") (xs:=[.attr (.fresh v)]) r103 (by simp [T.ok]) rfl

theorem exact_value (hs : StateOK s.val) :
    OutputOK (read s c v) ↔ Value s.val (.val v) := by
  change ((returned s v).val.ok = true ∧ Outcome (returned s v).val) ↔ _
  rw [returned_eq hs]
  constructor
  · exact fun h => h.2.payload rfl
  · intro ok
    have out : Outcome (.node "out_ter" [s.val,result "normal" (.val v)]) :=
      .terminated hs (.normal (.value ok))
    exact ⟨out.clean,out⟩

end JsProof.JSCert.Typed.Invariant.PropertyRead

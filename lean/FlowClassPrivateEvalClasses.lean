import FlowClassPrivateEvalRead
import Test262ClassPrivateEvalMethod

/-! Allocate both classes before evaluating the positive and negative
    calls. A static receiver is the actual constructor identity. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.PrivateEval.DirectFlow
open Values Objects FreshFlow
open Flow (Runs)

variable {s t : Fresh.World} {m : PrivateEval.Method} {p : PrivateEval.Pair}

def receiver (static : Bool) (cls : Fresh.ClassInfo) : FreshFlow.Task ObjectId :=
  if static then .done cls.cls.ctor else create cls

theorem receiver_iff {static cls id} :
    Runs machine (receiver static cls) s id t ↔ Receiver static cls s id t := by
  rw [receiver,Receiver]
  split
  · rw [Runs.done_iff]
    exact ⟨fun h => ⟨h.1.symm,h.2.symm⟩,fun h => ⟨h.1.symm,h.2.symm⟩⟩
  · exact create_spec

def classes (m : PrivateEval.Method) : FreshFlow.Task PrivateEval.Pair :=
  (build none [] none ⟨[m.slot,m.item],none⟩).bind fun first =>
  (build none [] none ⟨[m.other],none⟩).bind fun second =>
  if first.cls.ctor < second.cls.ctor then
    (receiver m.slot.isStatic first).bind fun id =>
    .read fun state => .done ⟨first,second,id,state⟩
  else .blocked "class identity reused"

theorem classes_iff :
    Runs machine (classes m) {} p t ↔ m.Prepared p ∧ p.state = t := by
  rw [classes,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,one,rest⟩
    obtain ⟨_,_,two,rest⟩ := Runs.bind_iff.mp rest
    split at rest
    · rename_i fresh
      obtain ⟨_,_,made,last⟩ := Runs.bind_iff.mp rest
      rw [Runs.read_iff] at last
      cases last
      have first := (build_iff _ _ _ _).mp one
      exact ⟨⟨_,_,first,(build_iff _ _ _ _).mp two,fresh,
        (Fresh.lexical first).2.2.1,receiver_iff.mp made⟩,rfl⟩
    · cases rest
  · rintro ⟨⟨_,_,one,two,fresh,_,made⟩,rfl⟩
    refine ⟨_,_,(build_iff _ _ _ _).mpr one,Runs.bind_iff.mpr
      ⟨_,_,(build_iff _ _ _ _).mpr two,?_⟩⟩
    rw [ite_eq_left fresh]
    exact Runs.bind_iff.mpr ⟨_,_,receiver_iff.mpr made,.read .done⟩

def select (m : PrivateEval.Method) (p : PrivateEval.Pair) (key : String) :
    FreshFlow.Task Fresh.Closure :=
  fetch (fun w => publicMethod w.heap p.base key) fun method =>
  fetch (fun w => lookup method w.functions) fun f =>
  if f.item = m.item ∧ f.ctx.owner = p.first.cls.ctor then .done f
  else .blocked "wrong method or lexical environment"

theorem select_iff {key f} :
    Runs machine (select m p key) s f t ↔ m.Selected p s key f ∧ s = t := by
  rw [select,fetch_iff]
  constructor
  · rintro ⟨_,first,next⟩
    obtain ⟨_,found,last⟩ := fetch_iff.mp next
    split at last
    · rename_i eq
      cases last
      exact ⟨⟨_,first,found,eq⟩,rfl⟩
    · cases last
  · rintro ⟨⟨_,first,found,eq⟩,rfl⟩
    refine ⟨_,first,fetch_iff.mpr ⟨_,found,?_⟩⟩
    rw [ite_eq_left eq]
    exact .done

def positive (m : PrivateEval.Method) (p : PrivateEval.Pair) : FreshFlow.Task Unit :=
  (select m p m.name).bind fun f =>
  (result (m.activation f p.base m.args) m.thenRead).bind fun value =>
  if value = m.expect then .done () else .blocked "positive private eval value mismatch"

theorem positive_iff :
    Runs machine (positive m p) p.state () t ↔ m.Positive p t := by
  rw [positive,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,selected,rest⟩
    obtain ⟨picked,rfl⟩ := select_iff.mp selected
    obtain ⟨_,_,did,last⟩ := Runs.bind_iff.mp rest
    split at last
    · rename_i eq
      cases last
      rw [eq] at did
      exact ⟨_,picked,result_iff.mp did⟩
    · cases last
  · rintro ⟨_,selected,checked⟩
    refine ⟨_,_,select_iff.mpr ⟨selected,rfl⟩,Runs.bind_iff.mpr
      ⟨_,_,result_iff.mpr checked,?_⟩⟩
    rw [ite_eq_left rfl]
    exact .done

end JsProof.Test262.Classes.PrivateEval.DirectFlow

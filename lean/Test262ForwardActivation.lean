import ObjectArgumentsMap
import Test262ArgumentsRules
import Test262FrameWitness

/-! One ordinary function forwards its own arguments object to a
pristine Array method. The incoming Script nodes remain in place. The
callee has a private formal environment. Indexed writes and deletion use
the same parameter-map transitions as the descriptor Script profile. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.ForwardScripts
open Objects Values
open ArgumentScripts (Frame Link)

abbrev Realm := FrameScripts.Realm
abbrev State := FrameScripts.State
abbrev V := Objects.Value

-- FrameScripts and DescriptorScripts share the same property projection.
theorem visible_eq (proto : ObjectId) (args : List V) :
    Arguments.visible proto args = ArrayCallback.argumentRecord proto args := rfl

def environment (h : Realm) : DescriptorScripts.Store := ⟨h.nodes,{}⟩

def start (strict : Bool) (h : Realm) (p : ArgumentScripts.Program) : Option Frame := do
  let vs ← p.args.mapM DescriptorScripts.scalarValue
  let (.normal (.object i),a) ← DescriptorScripts.actuals (environment h) vs | none
  return ArgumentScripts.setup strict p vs a i

def prepare (strict : Bool) (h : Realm) (p : ArgumentScripts.Program) : Option Frame :=
  (start strict h p).bind fun first => ArgumentScripts.execute strict false first p.body

def Started (strict : Bool) (h : Realm) (p : ArgumentScripts.Program) (first : Frame) : Prop :=
  ∃ vs i a, p.args.mapM DescriptorScripts.scalarValue = some vs ∧
    DescriptorScripts.actuals (environment h) vs = some (.normal (.object i),a) ∧
    first = ArgumentScripts.setup strict p vs a i

def Prepared (strict : Bool) (h : Realm) (p : ArgumentScripts.Program) (last : Frame) : Prop :=
  ∃ first, Started strict h p first ∧ ArgumentScripts.Steps strict false first p.body last

variable {strict : Bool} {h : Realm} {p : ArgumentScripts.Program} {first last : Frame}

theorem start_iff : start strict h p = some first ↔ Started strict h p first := by
  constructor
  · intro ok
    obtain ⟨vs,values,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨result,a⟩,made,done⟩ := Assign.bind_some_iff.mp rest
    cases result with
    | normal v =>
      cases v with
      | object i => cases done; exact ⟨vs,i,a,values,made,rfl⟩
      | _ => cases done
    | _ => cases done
  · rintro ⟨vs,i,a,values,made,rfl⟩
    exact Assign.bind_some_iff.mpr ⟨vs,values,Assign.bind_some_iff.mpr ⟨_,made,rfl⟩⟩

theorem prepare_iff : prepare strict h p = some last ↔ Prepared strict h p last := by
  rw [prepare,Assign.bind_some_iff]
  exact ⟨fun ⟨_,began,ran⟩ => ⟨_,start_iff.mp began,ArgumentScripts.execute_iff.mp ran⟩,
    fun ⟨_,began,ran⟩ => ⟨_,start_iff.mpr began,ArgumentScripts.execute_iff.mpr ran⟩⟩

theorem Prepared.unique {other : Frame} (one : Prepared strict h p last)
    (two : Prepared strict h p other) : last = other := by
  obtain ⟨a,began,ran⟩ := one
  obtain ⟨b,also,finished⟩ := two
  have same := Option.some.inj ((start_iff.mpr began).symm.trans (start_iff.mpr also))
  subst b
  exact ran.unique finished

theorem Started.initial_map (ok : Started strict h p first) :
    ∃ vs, p.args.mapM DescriptorScripts.scalarValue = some vs ∧
      first.links = (if strict then [] else ArgumentScripts.aliases 0 p.params vs) ∧
      first.links.length = (if strict then 0 else min p.params.length vs.length) := by
  obtain ⟨vs,i,a,values,_,rfl⟩ := ok
  refine ⟨vs,values,rfl,?_⟩
  cases strict with
  | true => rfl
  | false => exact ArgumentScripts.alias_length 0 p.params vs

theorem Prepared.unmapped (ok : Prepared true h p last) : last.links = [] := by
  obtain ⟨first,began,steps⟩ := ok
  obtain ⟨_,_,empty,_⟩ := began.initial_map
  cases lastLinks : last.links with
  | nil => rfl
  | cons l links =>
    have absent : l ∉ first.links := by rw [empty]; exact List.not_mem_nil
    exact False.elim (steps.no_relink absent (by rw [lastLinks]; exact List.mem_cons_self))

theorem Prepared.no_relink {link : Link} (ok : Prepared strict h p last)
    (began : Started strict h p first) (absent : link ∉ first.links) : link ∉ last.links := by
  obtain ⟨other,started,steps⟩ := ok
  have same := Option.some.inj ((start_iff.mpr began).symm.trans (start_iff.mpr started))
  subst other
  exact steps.no_relink absent

theorem Prepared.origin (ok : Prepared strict h p last) :
    ∃ vs a, p.args.mapM DescriptorScripts.scalarValue = some vs ∧
      DescriptorScripts.actuals (environment h) vs = some (.normal (.object last.id),a) ∧
      h.node last.id = none ∧ a.node last.id =
        some (ArrayCallback.argumentRecord ArrayScripts.objectProto vs) ∧
      (∀ j o, h.node j = some o → a.node j = some o) := by
  obtain ⟨first,⟨vs,i,a,values,made,rfl⟩,steps⟩ := ok
  have origin : last.id = i := steps.identity
  obtain ⟨_,fresh,own,kept⟩ := DescriptorScripts.fresh_arguments _ _ made
  rw [origin]
  exact ⟨vs,a,values,made,fresh,own,kept⟩

/-- Restore the outer lexical environment while retaining the mutated
nodes. The optional escaping assignment only targets an existing outer variable. -/
def restore (h : Realm) (m : Frame) : Realm :=
  ⟨m.heap.nodes,{h.extra with arguments := m.id :: h.extra.arguments}⟩

def resume (h : Realm) (m : Frame) (capture : Option String) : Option Realm := do
  let t := restore h m
  let some name := capture | return t
  guard ((FrameScripts.lookup t name).isSome)
  return FrameScripts.bindName t name (.object m.id)

theorem restore_node (h : Realm) (m : Frame) (i : ObjectId) :
    (restore h m).node i = m.heap.node i := rfl

theorem restore_outer (h : Realm) (m : Frame) (id : String) :
    FrameScripts.lookup (restore h m) id = FrameScripts.lookup h id := rfl

theorem resume_node {capture : Option String} {t : Realm} (ok : resume h last capture = some t)
    (i : ObjectId) : t.node i = last.heap.node i := by
  cases capture with
  | none => cases ok; rfl
  | some name =>
    obtain ⟨_,_,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq; rfl

end JsProof.Test262.ForwardScripts

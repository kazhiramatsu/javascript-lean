import Test262TemporalRelativeRejectAccess

/-!
A prototype call checks its receiver's brand. Static comparison copies
both durations in argument order. Failure of relativeTo conversion
then produces a fresh RangeError with the local constructor.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeReject
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.RelativeReject (Form fails Denied dispatch)
open TemporalInvalid (Realm Site Live Row Caught)
open TemporalRound (Point Held Created)
open TemporalPrecision (Pristine Bag)
open GeneratorMeta (V key ascii guarded unpack)
variable {S : Type} {w t v z : World S} {i j k fn : ObjectId} {r : Realm}
  {p : Program} {a : Action} {x : Text} {strict : Bool}

def Copy (r : Realm) (i : ObjectId) (w t : World S) :=
  ∃ pt k, Held r w pt i ∧ pt.payload.family = .duration ∧
    Created r w pt k t ∧ Held r t pt k ∧ k ≠ i

theorem copy (obj : DurationAt r w i) : ∃ t, Copy r i w t ∧ w.extendsHeap t := by
  obtain ⟨pt,h,f,valid⟩ := obj
  obtain ⟨k,t,made,held,wt⟩ := TemporalRound.create r w valid
  refine ⟨t,⟨pt,k,h,f,made,held,?_⟩,wt⟩
  intro eq
  obtain ⟨_,_,_,_,node⟩ := h.ready
  rw [← eq,made.2.2.1] at node
  cases node

def Entered (r : Realm) (m : Method) (i j id : ObjectId) (w t : World S) : Prop :=
  match m with
  | .compare => ∃ u, Copy r i w u ∧ Copy r j u t
  | .round | .total => t = w ∧ TemporalInvalid.Enters m.site w i [.object id]

theorem entered (m : Method) (id : ObjectId) (pair : Operands r w i j) :
    ∃ t, Entered r m i j id w t ∧ w.extendsHeap t := by
  cases m with
  | compare =>
    obtain ⟨u,one,wu⟩ := copy pair.first
    obtain ⟨t,two,ut⟩ := copy (pair.second.more wu)
    exact ⟨t,⟨u,one,two⟩,World.append wu ut⟩
  | round => exact ⟨w,⟨rfl,TemporalInvalid.enters pair.first.ready _⟩,World.unchanged _⟩
  | total => exact ⟨w,⟨rfl,TemporalInvalid.enters pair.first.ready _⟩,World.unchanged _⟩

def ReadMethod (r : Realm) (m : Method) (i : ObjectId) (w : World S) :=
  m.site.op.proto = true → TemporalInvalid.MemberLookup r m.site w i

structure Call (strict : Bool) (r : Realm) (fn : ObjectId) (a : Action) (i j : ObjectId)
    (x : Text) (w z : World S) : Prop where
  listed : a.method.site.target.Listed
  saved : Operands r w i j
  evaluate : ∃ value u t id v,
    Build r w x a.form value u ∧
    TemporalBuiltin.Resolved strict u.heap r.root r.fn a.method.site.target ∧
    r.calls r.fn = true ∧ ReadMethod r a.method i u ∧
    id = u.heap.nodes.length ∧ t = u.push ((a.options value).object r fn) none ∧
    Entered r a.method i j id t v ∧ Access r v id a value x ∧
    (∀ env, Denied env a.form x ∧ ∀ normal,
      dispatch env a.form x (TemporalInvalid.raiseRange r v) normal =
        TemporalInvalid.raiseRange r v) ∧ Caught r v z

theorem call (strict : Bool) (home : Home r fn a w) (pair : Operands r w i j)
    (ok : a.checked = true) (bad : fails a.form x = true) :
    ∃ z, Call strict r fn a i j x w z ∧ w.extendsHeap z := by
  obtain ⟨value,u,literal,wu,inspect⟩ := build home x
  have live := (home.keep wu).live
  have member : ReadMethod r a.method i u := by
    intro proto
    have ready := (pair.more wu).first.ready
    have eq : a.method.site.family = .duration := by cases a.method <;> rfl
    exact TemporalInvalid.Ready.method (eq.symm ▸ ready) live proto
  obtain ⟨_,node,_,ut⟩ := World.push_state u ((a.options value).object r fn) none
  have wt := World.append wu ut
  obtain ⟨v,entered_,tv⟩ := entered a.method u.heap.nodes.length (pair.more wt)
  have wv := World.append wt tv
  have links := access (home.keep wv) ok (tv.2 _ _ node).1 (inspect _ (World.append ut tv))
  obtain ⟨z,caught,vz⟩ := TemporalInvalid.caught (home.keep wv).live
  exact ⟨z,⟨TemporalBuiltin.listed (Bool.and_eq_true_iff.mp ok).1,pair,value,u,_,_,v,literal,
    live.resolved strict,live.callable,member,rfl,rfl,entered_,links,fun env =>
    ⟨RelativeReject.denied bad env,RelativeReject.stops bad env _⟩,caught⟩,World.append wv vz⟩

end JsProof.Test262.TemporalRelativeReject

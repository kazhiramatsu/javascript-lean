import Test262TemporalOverflowConversion

/-!
Member lookup precedes argument evaluation. The options object is fresh
and the options gate follows conversion of the first argument. Internal
calls keep the same receiver and the exact two argument values.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverflow
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalTypes (Part Stored Clean)
open TemporalConstruct (Input)
open TemporalTypes (Bag Access)
open TemporalDefault (Amount Slot Allocated)
open Values (Number Text)

variable {S : Type} {r : Realm} {w u v t : World S} {i j : ObjectId} {s : Site} {x : Text}

inductive Operand where
  | fixed (e : Item) (y : Objects.Value)
  | fresh (xs : Bag)

def Operand.item : Operand → Item
  | .fixed e _ => e
  | .fresh xs => .fields xs

def Bound (r : Realm) (w : World S) : Operand → Prop
  | .fixed e y => Held r w e y
  | .fresh _ => True

inductive Load (r : Realm) (w : World S) : Operand → Objects.Value → World S → Prop where
  | fixed {e y} : Held r w e y → Load r w (.fixed e y) y w
  | fresh {xs i t : _} :
      TemporalTypes.Made r w xs i t → Load r w (.fresh xs) (.object i) t

variable {arg : Operand} {strict : Bool}

theorem load (h : Bound r w arg) :
    ∃ y u, Load r w arg y u ∧ Held r u arg.item y ∧ w.extendsHeap u := by
  cases arg with
  | fixed e y => exact ⟨_,_,.fixed h,h,World.unchanged _⟩
  | fresh xs =>
    obtain ⟨_,_,made,stored,ext⟩ := TemporalTypes.made r w xs
    exact ⟨_,_,.fresh made,.record stored,ext⟩

structure Context (r : Realm) (s : Site) (w : World S) (i : ObjectId) (arg : Operand) : Prop where
  env : Env r s w
  receiver : s.op.proto = true → Ready r w s.family i
  input : Bound r w arg
  valid : suitable s arg.item = true

theorem Context.later (h : Context r s w i arg) (ext : w.extendsHeap t) :
    Context r s t i arg := by
  refine ⟨h.env.later ext,fun yes => (h.receiver yes).preserved ext,?_,h.valid⟩
  have bound := h.input
  cases arg with
  | fixed e y => exact Held.later bound ext
  | fresh xs => trivial

structure Call (strict : Bool) (r : Realm) (s : Site) (i : ObjectId)
    (arg : Operand) (x : Text) (w u v z t : World S) (y : Objects.Value) : Prop where
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn s.target
  callable : r.calls r.fn = true
  property : s.op.proto = true → TemporalInvalid.MemberLookup r s w i
  leading : Load r w arg y u
  fresh : u.heap.node u.heap.nodes.length = none
  created : v = u.push (request.bag r x) none
  enter : s.op.proto = true → TemporalInvalid.Enters s v i [y,.object u.heap.nodes.length]
  prepared : Converted r s v arg.item y z
  failed : RejectedAt r s x z u.heap.nodes.length t

def Invoke (strict : Bool) (r : Realm) (s : Site) (i : ObjectId)
    (arg : Operand) (x : Text) (w t : World S) :=
  ∃ u v z y, Call strict r s i arg x w u v z t y

theorem invoke (strict : Bool) (h : Context r s w i arg) (bad : rejected x = true) :
    ∃ t, Invoke strict r s i arg x w t ∧ w.extendsHeap t := by
  obtain ⟨y,u,first,held,wu⟩ := load h.input
  have env := h.env.later wu
  obtain ⟨fresh,node,_,_,uv⟩ := TemporalOptions.created env.options request x
  obtain ⟨z,ready,vz⟩ := convert (held.later uv) (env.later uv).fields h.valid
  have wz := World.append wu (World.append uv vz)
  obtain ⟨t,stop,zt⟩ := rejectAt (h.env.later wz) bad (vz.2 _ _ node).1
  exact ⟨_,⟨u,_,z,y,h.env.live.resolved strict,h.env.live.callable,
    fun a => (h.receiver a).method h.env.live a,first,fresh,rfl,
    fun a => TemporalInvalid.enters ((h.receiver a).preserved (World.append wu uv)) _,
    ready,stop⟩,World.append wz zt⟩

end JsProof.Test262.TemporalOverflow

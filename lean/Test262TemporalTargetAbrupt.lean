import Test262TemporalTargetRealm

/-!
Resolve the Temporal target after binding the wrapper. The Reflect call
collects the argument array before selecting a prototype. The exception
has the expected Test262Error constructor via inherited property lookup
and no Temporal slots. Its identity survives both call boundaries.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTarget
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Target
open GeneratorMeta (key ascii V)
open TemporalHelpers (Matches Helper)
open TemporalBuiltin (ValueSlot PrototypeSlot)

open ConstructorRealm (protoKey)
open ArrayCallback.Dense (buffer)

structure Catch (r : Realm) (u : World S) (i : ObjectId) (t : World S) : Prop where
  exactId : i = u.heap.nodes.length
  fresh : u.heap.node i = none
  result : t = u.push (exception r.errorProto) none
  unbranded : ∀ f, t.slots i f = false
  message : Get plain t.heap i messageKey (.object i) 1 (.normal (.primitive (.text [])),t.heap)
  ctor : Get plain t.heap i constructorKey (.object i) 2 (.normal (.object r.errorCtor),t.heap)

structure Abrupt (r : Realm) (w : World S) (xs : List V) (v : Payload)
    (f b g a i : ObjectId) (u z t : World S) : Prop where
  install : Prepared w r.functionProto f b g u
  resolved : ∀ strict, TemporalBuiltin.Resolved strict u.heap r.root r.ctor (.ctor v.family.name)
  dense : z = u.push (buffer (some r.arrayProto) xs) none
  node : z.heap.node a = some (buffer (some r.arrayProto) xs)
  enter : Reflection.Construct.select (canConstruct r.ctor b) z.heap
    (.object r.ctor) (some (.object b)) = some (r.ctor,b)
  argument : Get (raising b g r.errorProto) z.heap b protoKey (.object b) 1
    (.throwValue (.object i),t.heap)
  observed : Reflects z r.ctor b g r.errorProto a xs v
  stopped : ∀ df j h, construct (abruptOps b g r.errorProto) df z b v ≠ some (.normal j,h)
  caught : Catch r z i t

variable {S : Type} {w t : World S} {r : Realm} {v : Payload} {xs : List V}

theorem caught {f} (live : Live r f w) :
    Catch r w w.heap.nodes.length (w.push (exception r.errorProto) none) := by
  obtain ⟨fresh,node,_,ext⟩ := World.push_state w (exception r.errorProto) none
  obtain ⟨_,base,ctor⟩ := (live.kept ext).error
  refine ⟨rfl,fresh,rfl,World.unbranded _ _,
    ⟨_,.own node (Object.own_put _ _ _),.data⟩,?_⟩
  exact ⟨_,.parent node rfl rfl (.own base ctor),.data⟩

def Throws (r : Realm) (w : World S) (xs : List V) (v : Payload) (t : World S) :=
  ∃ f b g a i u z, Abrupt r w xs v f b g a i u z t

theorem abrupt (live : Live r v.family w) (small : xs.length ≤ Arrays.maxLength) :
    ∃ t, Throws r w xs v t ∧ w.extendsHeap t := by
  obtain ⟨f,b,g,u,setup⟩ := prepare r.functionProto w
  let a := u.heap.nodes.length
  let buf := buffer (some r.arrayProto) xs
  let z := u.push buf none
  obtain ⟨_,node,_,uz⟩ := World.push_state u buf none
  have see := getter (w := z) r.errorProto (uz.2 _ _ setup.target).1
  have current := live.kept setup.original
  have full := current.kept uz
  have no (df) := no_instance (ops := abruptOps b g r.errorProto) (df := df) (v := v) (w := z) see
  exact ⟨_,⟨f,b,g,a,_,u,z,setup,current.resolved,rfl,node,enabled _ _ _,see,
    reflects r.ctor v node small see,no,caught full⟩,
    World.append (World.append setup.original uz) (World.push_preserves _ _ _)⟩

end JsProof.Test262.TemporalTarget

import Test262ProxyQueryRealm

/-!
A switch uses first matching string or symbol identity. For the
same key-only domain includes uses the very same equivalence relation.
The has method receives two arguments, get receives three. The literal
handler name is looked up separately for the requested operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyQuery
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)
open ProxyForward (Entry initial objectProto functionProto arrayProto callId targetId handlerId
  innerId outerOwner outerId contextId otherId resultId plain links inert invokes
  readThrough getThrough)
open ProxyForward (trapId)
open Proxies.Forward (Queries)

def casesFor (k : V) : List (Key × V) → V
  | [] => .undef
  | (name,v)::rest =>
    if Properties.same (Presence.keyValue name) k then v else casesFor k rest

def member (names : List Key) (k : V) :=
  names.any fun name => Properties.same (Presence.keyValue name) k

theorem keyIdentity (a b : Key) :
    Properties.same (Presence.keyValue a) (Presence.keyValue b) = true ↔ a = b := by
  rw [Properties.same_iff]
  constructor
  · cases a <;> cases b <;> intro eq <;> cases eq <;> rfl
  · intro eq; cases eq; rfl

theorem membership (k : Key) (names : List Key) :
    member names (Presence.keyValue k) = true ↔ k ∈ names := by
  induction names with
  | nil => exact ⟨fun h => (by cases h),fun h => (by cases h)⟩
  | cons name names ih =>
    rw [member] at ih ⊢
    rw [List.any_cons,Bool.or_eq_true,keyIdentity,ih,List.mem_cons,eq_comm (a := name)]

def callback (s : Section) : BoundForward.Call Unit := fun h id self args => do
  guard (id = trapId ∧ self = .object handlerId)
  match s.trap,args with
  | some (.switchKey rows),[.object target,v,_] =>
    guard (target = targetId)
    return (.normal (casesFor v rows),h)
  | some (.includes names),[.object target,v] =>
    guard (target = targetId)
    return (.normal (flag (member names v)),h)
  | _,_ => none

structure View where
  queries : Queries Unit
  h : Memory
  base : ObjectId
  self : V

def Section.ops (s : Section) : Queries Unit :=
  ⟨links,ProxyForward.lookup "get",ProxyForward.lookup "has",getAccessor s.target,callback s⟩

def view (s : Section) : Origin → View
  | .direct => ⟨s.ops,realm s,s.exposed,.object s.exposed⟩
  | .child =>
    let (id,t) := Forward.child (realm s) s.exposed
    ⟨s.ops,t,s.exposed,.object id⟩
  | .sibling =>
    let (id,t) := Forward.child (realm s) outerId
    ⟨{s.ops with links := sibling},t,outerId,.object id⟩

def Wanted.value (v : View) : Wanted → V
  | .actual x => x
  | .self => v.self

def read (v : View) (k : Key) (wanted : Wanted) : Bool :=
  match Forward.read v.queries k v.self 3 v.h v.base with
  | some (.normal x,_) => Properties.same x (wanted.value v)
  | _ => false

def has (v : View) (k : Key) (expected : Bool) : Bool :=
  match Forward.has v.queries k 3 v.h v.base with
  | some (.normal x,_) => decide (x = expected)
  | _ => false

def Reads (v : View) (k : Key) (wanted : Wanted) : Prop :=
  ∃ t, Forward.Dispatched v.queries.links v.queries.readMethod
    (Forward.getPlain v.queries k v.self) (Forward.getTrap v.queries k v.self)
    3 v.h v.base (.normal (wanted.value v),t)

def Has (v : View) (k : Key) (expected : Bool) : Prop :=
  ∃ t, Forward.Dispatched v.queries.links v.queries.hasMethod
    (fun h i => Presence.direct h i k) (Forward.hasTrap v.queries k)
    3 v.h v.base (.normal expected,t)

theorem reads {v k wanted} (ok : read v k wanted = true) : Reads v k wanted := by
  rw [read] at ok
  split at ok
  next x h got =>
    rw [(Properties.same_iff _ _).mp ok] at got
    exact ⟨h,Forward.through_iff.mp got⟩
  · contradiction

theorem present {v k expected} (ok : has v k expected = true) : Has v k expected := by
  rw [has] at ok
  split at ok
  next x h got =>
    rw [of_decide_eq_true ok] at got
    exact ⟨h,Forward.through_iff.mp got⟩
  · contradiction

end JsProof.Test262.ProxyQuery

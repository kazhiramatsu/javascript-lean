import ObjectIntlLegacyMatchArgs

/-!
Instantiate the common constructor rule on a world containing the
legacy slots. Explicit object literals are made before construction.
An omitted options argument gives a fresh null-prototype object during
initialization. Project away the unobserved locale payload.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LegacyMatch
open RegExpLegacyAccess (World State)
open ConstructorRealm (Ops instanceObject)
open Options (ascii field)

variable {S : Type} {h : World S}

def before (a : Setup) (h : World S) :=
  if a.bag.isEmpty then h else (h.allocate a.options).2

def created (a : Setup) (h : World S) :=
  ((before a h).allocate (instanceObject a.prototype)).2

def finish (a : Setup) (h : World S) :=
  if a.bag.isEmpty then ((created a h).allocate a.options).2 else created a h

def optionId (a : Setup) (h : World S) :=
  if a.bag.isEmpty then (created a h).nodes.length else h.nodes.length

theorem before_ok (r : Realm h) (a) : Realm (before a h) := by
  unfold before
  split
  · exact r
  · exact r.allocated _

theorem finish_ok (r : Realm h) (a) : Realm (finish a h) := by
  have made : Realm (created a h) := (before_ok r a).allocated _
  unfold finish
  split
  · exact made.allocated _
  · exact made

theorem options (a) (h : World S) :
    (finish a h).node (optionId a h) = some a.options := by
  unfold finish optionId
  cases yes : a.bag.isEmpty with
  | true => exact Heap.node_allocate (created a h) _
  | false =>
    rw [created,before,yes]
    exact Heap.allocate_preserves (h.node_allocate _) _

def ops (call : Calls (State S)) : Ops (State S) := ⟨call,fun _ => none,1⟩

def Started (a : Setup) (h : World S) : Prop :=
  ∀ (call : Calls (State S)) (T : Type) (k : Allocate.Initializer (State S) T),
  let o := ops call
  let args := a.args h.nodes.length
  Allocate.begin a.service a.target (some a.target) args (before a h)
    (Allocate.ordinary o) o (fun _ => a.prototype) k =
      k (before a h).nodes.length args (created a h)

theorem started (r : Realm h) (a : Setup) : Started a h := by
  intro call T k o args
  have get : Get o.calls (before a h) a.target ConstructorRealm.protoKey
      (.object a.target) o.fuel (.normal (.object a.prototype),before a h) :=
    ⟨_,.own ((before_ok r a).service a) (Object.own_put _ _ _),.data⟩
  have hit := ConstructorRealm.own_object (op:=o) (fallback:=fun _ => a.prototype) get
  rw [Allocate.begin,invoked,Allocate.ordinary_agrees,instanceAt,hit]
  rfl

inductive OptionsRead (a : Setup) (h : World S) (call : Calls (State S)) :
    List String → Prop where
  | done : OptionsRead a h call []
  | step : Get call (finish a h) (optionId a h) (field k) (.object (optionId a h)) 2
      (.normal (Options.Record.read a.bag k),finish a h) →
    OptionsRead a h call ks → OptionsRead a h call (k::ks)

theorem scanned (r : Realm h) (a call keys) : OptionsRead a h call keys := by
  induction keys with
  | nil => exact .done
  | cons k _ ih => exact .step (optionGet (finish_ok r a) (options a h) k call) ih

structure Made (a : Setup) (h : World S) : Prop where
  started : Started a h
  fresh : (before a h).node (before a h).nodes.length = none
  literal : (finish a h).node (optionId a h) = some a.options
  inspected : ∀ call, OptionsRead a h call (Options.names a.service)
  valid : Valid a.service (ascii a.tag) a.bag
  branded : ∀ tags, initialized (register tags (before a h).nodes.length a.service)
    a.service.name (.object (before a h).nodes.length) = true
  retained : Realm (finish a h)
  noSlotChange : (finish a h).extra = h.extra

theorem made (r : Realm h) (a : Setup) : Made a h := by
  refine ⟨started r a,(before a h).allocate_fresh (instanceObject a.prototype),options a h,
    fun call => scanned r a call _,valid a,fun tags => initialized_here tags _ _,finish_ok r a,?_⟩
  unfold finish created before
  cases a.bag.isEmpty <;> rfl

end JsProof.Objects.Intl.LegacyMatch

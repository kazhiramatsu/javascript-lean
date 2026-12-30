import Test262ErrorCauseBuild

/-!
A sequence preserves pre-existing values and attributes. The same constructor loop may combine fresh cause object identity checks, a full destructive descriptor probe, absent options, explicitly undefined and an empty options object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorCause
open JsProof.Values JsProof.Objects
open Objects.ErrorText (messageKey)
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorFamily (Family)
open ErrorIdentity (place Live Ready seed Target)
open ErrorRender (noGetters)

def causeObject (s : Text) := plain.put messageKey (.fresh (text s))

inductive Operation where
  | message
  | cause (s : Text)
  | noOptions
  | explicit
  | empty
  deriving Repr, Lean.ToExpr

def Operation.input (h : Store) : Operation → Store
  | .cause s => (place h false (causeObject s)).2
  | _ => h

def Operation.choice (h : Store) : Operation → Choice
  | .cause _ => .supplied (.object h.nodes.length)
  | .explicit => .supplied .undef
  | .empty => .empty
  | _ => .omitted

theorem Operation.prepared {h : Store} (ok : Ready h) (op : Operation) :
    Ready (op.input h) ∧ Extension h (op.input h) := by
  cases op with
  | cause => exact ⟨ok.placed _ _,.add _ _ _⟩
  | _ => exact ⟨ok,.refl _⟩

def Operation.verified (h t : Store) (i : ObjectId) (m : Text) (u : Store) : Operation → Prop
  | .message => Probe noGetters t i (ascii "message") (text m) u
  | .cause s =>
    t.node h.nodes.length = some (causeObject s) ∧
    Probe noGetters t i (ascii "cause") (.object h.nodes.length) u
  | .noOptions | .empty => u = t ∧ ∃ o, u.node i = some o ∧ o.own causeKey = none
  | .explicit =>
    u = t ∧ (∃ o, u.node i = some o ∧ o.own causeKey = some (hidden .undef)) ∧
    Get noGetters t i causeKey (.object i) 1 (.normal .undef,t)

structure Task where
  kind : ErrorIdentity.Kind
  message : Text
  operation : Operation
  deriving Repr, Lean.ToExpr

def Task.Step (h u : Store) (task : Task) :=
  let m := task.message
  let op := task.operation
  ∃ t i obj, Made (op.input h) task.kind (some m) (op.choice h) t i obj ∧
    op.verified h t i m u ∧ Changed t u i

theorem probe_at {h : Store} (o : Object) (seen : h.node i = some o)
    (desc : o.own (.string s) = some (hidden v)) :
    ∃ t, Probe noGetters h i s v t ∧ Changed h t i := by
  obtain ⟨t,p⟩ := probe noGetters seen desc
  have frame := p
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,same⟩ := frame
  exact ⟨t,p,same⟩

theorem Operation.read {h t : Store} (op : Operation)
    (done : Made (op.input h) k (some m) (op.choice h) t i obj) :
    ∃ u, op.verified h t i m u ∧ Changed t u i := by
  cases op with
  | message =>
    exact probe_at (s:=ascii "message") (v:=text m) obj done.node done.message
  | noOptions | empty =>
    exact ⟨_,⟨rfl,obj,done.node,done.cause⟩,.refl _ _⟩
  | explicit =>
    have got : obj.own causeKey = some (hidden .undef) := done.cause
    exact ⟨_,⟨rfl,⟨_,done.node,got⟩,⟨_,.own done.node got,.data⟩⟩,.refl _ _⟩
  | cause s =>
    have keep := done.extension.keeps _ _ (ErrorIdentity.place_node h false (causeObject s))
    obtain ⟨u,p,frame⟩ := probe_at (s:=ascii "cause") (v:=.object h.nodes.length)
      obj done.node done.cause
    exact ⟨u,⟨keep,p⟩,frame⟩

theorem Task.step {h : Store} (ok : Ready h) (task : Task)
    (available : Supplied h task.kind) (valid : Strings.allowed task.message = true) :
    ∃ t, task.Step h t ∧ Ready t ∧ Extension h t := by
  let op := task.operation
  have allowed : Permitted (some task.message) := by
    intro s eq
    cases eq
    exact valid
  obtain ⟨start,fresh⟩ := op.prepared ok
  obtain ⟨t,i,o,made⟩ := make start (supplied_next available fresh) allowed (op.choice h)
  obtain ⟨u,observed,frame⟩ := op.read made
  have bound := Nat.le_trans fresh.size made.fresh
  have prefix_ := fresh.trans made.extension
  refine ⟨u,⟨t,i,o,made,observed,frame⟩,
    after_edit made.valid (Nat.le_trans ok.length bound) frame,?_,?_⟩
  · rw [frame.1];exact prefix_.size
  · intro j n previous
    have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Heap.node_lt previous) bound)
    exact (frame.2.2 _ ne).trans (prefix_.keeps _ _ previous)

inductive Sequence : Store → List Task → Store → Prop where
  | nil : Sequence h [] h
  | cons : x.Step h u → Sequence u xs t → Sequence h (x::xs) t

theorem run {h : Store} (ok : Ready h) (tasks : List Task)
    (allowed : ∀ task ∈ tasks, Supplied h task.kind ∧ Strings.allowed task.message = true) :
    ∃ u, Sequence h tasks u ∧ Ready u ∧ Extension h u := by
  induction tasks generalizing h with
  | nil => exact ⟨_,.nil,ok,.refl _⟩
  | cons task tail ih =>
    have first := allowed task (.head _)
    obtain ⟨u,done,ready,prefix_⟩ := task.step ok first.1 first.2
    have valid (x) (member : x ∈ tail) : Supplied u x.kind ∧ Strings.allowed x.message = true :=
      let prior := allowed x (.tail _ member)
      ⟨supplied_next prior.1 prefix_,prior.2⟩
    obtain ⟨t,rest,valid,ext⟩ := ih ready valid
    exact ⟨t,.cons done rest,valid,prefix_.trans ext⟩

end JsProof.Test262.ErrorCause

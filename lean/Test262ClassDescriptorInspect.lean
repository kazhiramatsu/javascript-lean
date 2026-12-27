import Test262ClassDescriptorTest

/-!
Inspector calls are resolved by name in the parsed source. The profile
admits only descriptors carrying at least one registered method, getter or
setter. A successful destructive probe leaves the earlier snapshot intact.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDescriptor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open ClassShape (Name)
open ClassStatic (Kind)
open IntrinsicOwn (Part)
open CompoundAccess (plain constant)
open JsProof.Test262.Runtime (Lexeme)


def holder (h : World) (cls : Class) (prototype : Bool) : Option ObjectId := do
  let .object id ← ObjectBox.lookup h cls.name | none
  guard (decide (id = cls.layout.ctor))
  if prototype then
    let .object j ← (normal (Objects.get dataOnly h id (key "prototype") (.object id)
        h.nodes.length)).map Prod.fst | none
    guard (decide (j = cls.layout.prototype))
    return j
  return id

def Scope.member (s : Scope) : Descriptor → Bool
  | .data (.object fn) .. => (s.resolve fn).isSome
  | .accessor (some fn) .. | .accessor none (some fn) .. => (s.resolve fn).isSome
  | _ => false

def Scope.supports (s : Scope) (h : World) (id : ObjectId) (k : Key) : Bool :=
  ((h.node id).bind fun o => o.own k).any s.member

def probe (h : World) (id : ObjectId) (k : Key) (helper : Bool) :=
  if helper then verify h id k else some h

def Probed (h : World) (id : ObjectId) (k : Key) (helper : Bool) (u : World) : Prop :=
  if helper then Verified h id k u else h = u

def inspect (p : Program) (m : Machine) (name owner : String) (proto : Bool) (k : Key) :
    Option World := do
  let f ← p.has name
  let c ← m.scope.find owner
  let id ← holder m.heap c proto
  guard (m.scope.supports m.heap id k)
  let (j,t) ← snapshot m.heap id k
  let u ← probe t id k f.helper
  check m.scope u j f.tests
  return u

def Inspected (p : Program) (m : Machine) (name owner : String) (proto : Bool) (k : Key)
    (u : World) :=
  ∃ f c id j t, p.has name = some f ∧ m.scope.find owner = some c ∧
    holder m.heap c proto = some id ∧ m.scope.supports m.heap id k = true ∧
    Snapshot m.heap id k j t ∧ Probed t id k f.helper u ∧ Checked m.scope u j f.tests

variable {s : Scope} {h t u : World} {j id : ObjectId} {k : Key} {b : Bool}
  {m : Machine} {p : Program} {name owner : String}

theorem probe_iff : probe h id k b = some t ↔ Probed h id k b t := by
  cases b with
  | true => exact verify_iff
  | false => exact ⟨fun ok => Option.some.inj ok,fun ok => congrArg some ok⟩

theorem inspected_iff :
    inspect p m name owner b k = some t ↔ Inspected p m name owner b k t := by
  constructor
  · intro ok
    obtain ⟨_,fn,ok⟩ := unpack ok
    obtain ⟨_,cls,ok⟩ := unpack ok
    obtain ⟨_,obj,ok⟩ := unpack ok
    obtain ⟨_,member,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,snap,ok⟩ := unpack ok
    obtain ⟨_,trial,ok⟩ := unpack ok
    obtain ⟨u,seen,done⟩ := unpack ok
    cases done
    cases u
    exact ⟨_,_,_,_,_,fn,cls,obj,guarded member,snapshot_iff.mp snap,probe_iff.mp trial,
      checked_iff.mp seen⟩
  · rintro ⟨_,_,_,_,_,fn,cls,obj,member,snap,trial,seen⟩
    exact repack fn (repack cls (repack obj (repack (x := ()) (by rw [member];rfl)
      (repack (snapshot_iff.mpr snap) (repack (probe_iff.mpr trial)
        (repack (checked_iff.mpr seen) rfl))))))

theorem retained (snap : Snapshot h id k j t) (trial : Probed t id k b u) :
    ∃ d, u.node j = some (IntrinsicOwn.materialize proto d) := by
  obtain ⟨o,d,node,_,_,fresh⟩ := snap
  refine ⟨d,?_⟩
  cases b with
  | false =>
    change t = u at trial
    subst u
    exact fresh.result
  | true =>
    obtain ⟨_,_,_,_,⟨_,_,_,_,_,second⟩,_,found,own,_,_,config,deleted,_,_⟩ := trial
    have preserved := second.preserves fresh.result
    have separate := fresh.distinct node
    rw [(Properties.delete_present found own config).1] at deleted
    cases deleted
    rw [Heap.node_setNode_other _ separate]
    exact preserved
end JsProof.Test262.ClassDescriptor

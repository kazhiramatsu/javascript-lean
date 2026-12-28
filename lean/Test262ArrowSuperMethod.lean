import Test262ArrowSuperStored

/-!
A call to super.increment() resolves its base through the home object's
prototype while retaining the lexical method receiver. The constructor
and method variants have different initialization rules. The latter
uses the default derived constructor and an ordinary method lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowSuper
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open GeneratorMeta (fn flag)
open ObjectBox (World Brand put)
open AssignmentProperty (Layout)
open CompoundAccess (plain constant)
open SuperCalls (Why Plan Receipt)

namespace Method
open Objects.SuperRef
open Objects.Compound (chain)
open SuperMethod (Scope FoundMethod seek seek_iff)

def owner (g : Classes) (receiver : ObjectId) : Scope :=
  ⟨g.child.prototype,receiver,true⟩

def frames (g : Classes) (receiver : ObjectId) :=
  SuperMethod.Form.arrow.frames (owner g receiver)

theorem seek_owner (g i) : FoundMethod (owner g i) (frames g i) :=
  SuperMethod.inherited _ _

def index := constant (str "increment")

def increment (g : Classes) (self : ObjectId) (h : World) (f receiver : V) :
    Option (Outcome ObjectBox.State V) := do
  let .object m := f | none
  guard (g.parentMethod = some m ∧ receiver = .object self)
  let u ← ClassDefault.increment h "calls"
  pure (.normal .undef,u)

def inherited (g : Classes) (i : ObjectId) (h : World) : Option World := do
  let (_,t) := h.allocate arrow
  let s ← seek (frames g i)
  let (.normal ref,v) ← resolve s.home s.receiver index t | none
  let (.normal (loc,f),w) ← read plain v ref | none
  let (.normal .undef,u) ← increment g i w f loc.receiver | none
  pure u

def Called (g : Classes) (i : ObjectId) (h u : World) :=
  let t := (h.allocate arrow).2
  ∃ ref v loc f w,
    FoundMethod (owner g i) (frames g i) ∧
    resolve g.child.prototype (owner g i).receiver index t = some (.normal ref,v) ∧
    Read plain v ref (.normal (loc,f),w) ∧
    increment g i w f loc.receiver = some (.normal .undef,u)

theorem inherited_iff {g i h u} :
    inherited g i h = some u ↔ Called g i h u := by
  have found := seek_iff.mpr (seek_owner g i)
  constructor
  · intro ok
    obtain ⟨s,method,rest⟩ := unpack ok
    cases Option.some.inj (found.symm.trans method)
    obtain ⟨⟨c,v⟩,pending,after⟩ := unpack rest
    cases c with
    | normal ref =>
      obtain ⟨⟨d,w⟩,got,after⟩ := unpack after
      cases d with
      | normal pair =>
        obtain ⟨loc,f⟩ := pair
        obtain ⟨⟨e,z⟩,called,out⟩ := unpack after
        cases e with
        | normal value =>
          cases value with
          | primitive x =>
            cases x <;> cases out
            exact ⟨ref,v,loc,f,w,seek_owner g i,pending,read_iff.mp got,called⟩
          | _ => cases out
        | _ => cases out
      | _ => cases after
    | _ => cases after
  · rintro ⟨ref,v,loc,f,w,_,pending,read,called⟩
    exact repack found (repack pending (repack (read_iff.mpr read) (repack called rfl)))

theorem Called.dispatch {g i h u} (ok : Called g i h u) :
    Objects.SuperRef.call plain g.child.prototype (owner g i).receiver index
      (increment g i) (h.allocate arrow).2 = some (.normal .undef,u) := by
  obtain ⟨ref,v,loc,f,w,_,pending,read,called⟩ := ok
  rw [Objects.SuperRef.call,chain,pending]
  exact repack rfl (repack (read_iff.mpr read) called)

theorem Called.receiver {g i h u} (ok : Called g i h u) :
    ∃ ref v loc f w,
      resolve g.child.prototype (owner g i).receiver index (h.allocate arrow).2 = some (.normal ref,v) ∧
      Read plain v ref (.normal (loc,f),w) ∧
      loc.receiver = .object i ∧ loc.base = ref.base ∧ ClassDefault.increment w "calls" = some u := by
  obtain ⟨ref,v,loc,f,w,_,pending,read,called⟩ := ok
  have kept := receiver_kept (read_iff.mpr read)
  cases f with
  | object j =>
    obtain ⟨_,checked,after⟩ := unpack called
    obtain ⟨_,bump,done⟩ := unpack after
    cases Option.some.inj done
    exact ⟨ref,v,loc,.object j,w,pending,read,(allowed checked).2,kept.2,bump⟩
  | _ => cases called

def inside (g : Classes) (h : World) : Option World := do
  let (i,t) ← enter g.frame h
  checkThis t i
  inherited g i t

theorem inside_iff {g h u} : inside g h = some u ↔
    ∃ i t, Invoked g.frame h (.normal i,t) ∧ binding t = some (.object i) ∧
      Called g i t u := by
  constructor
  · intro ok
    obtain ⟨⟨i,t⟩,first,next⟩ := unpack ok
    obtain ⟨_,bound,call⟩ := unpack next
    exact ⟨i,t,enter_iff.mp first,allowed bound,inherited_iff.mp call⟩
  · rintro ⟨i,t,ran,bound,call⟩
    exact repack (enter_iff.mpr ran) (repack (permit bound) (inherited_iff.mpr call))

def implicitClass (g : Classes) : ClassDefault.Class :=
  .derived g.child (.base g.base .empty) .default

def viaChild (g : Classes) (h : World) : Option World := do
  let (i,t) ← (implicitClass g).build h [] g.child.ctor
  let (.normal (.object m),v) ← Objects.get plain.calls t i (key "incrementer") (.object i)
    t.nodes.length | none
  guard (g.childMethod = some m)
  inherited g i v

theorem viaChild_iff {g h u} : viaChild g h = some u ↔
    ∃ i t m v, ClassDefault.Creates h (implicitClass g) [] g.child.ctor i t ∧
      Objects.Get plain.calls t i (key "incrementer") (.object i) t.nodes.length
        (.normal (.object m),v) ∧ g.childMethod = some m ∧ Called g i v u := by
  constructor
  · intro ok
    obtain ⟨⟨i,t⟩,build,after⟩ := unpack ok
    obtain ⟨⟨c,v⟩,lookup,next⟩ := unpack after
    cases c with
    | normal value =>
      cases value with
      | object m =>
        obtain ⟨_,checked,done⟩ := unpack next
        exact ⟨i,t,m,v,ClassDefault.creates_iff.mp build,Objects.get_iff.mpr lookup,
          allowed checked,inherited_iff.mp done⟩
      | _ => cases next
    | _ => cases next
  · rintro ⟨i,t,m,v,build,lookup,checked,ran⟩
    exact repack (ClassDefault.creates_iff.mpr build) (repack (Objects.get_iff.mp lookup)
      (repack (permit checked) (inherited_iff.mpr ran)))
end Method

end JsProof.Test262.ArrowSuper

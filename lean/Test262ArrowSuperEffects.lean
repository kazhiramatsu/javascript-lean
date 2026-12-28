import Test262ArrowSuperInvoke

/-!
An initialized binding and the previous receiver survive an abrupt second
super() call. The fresh object's prototype comes from newTarget. A successful
superclass body performs precisely one binary64 addition before the throw.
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

def localCount (h : World) := ObjectBox.lookup h "calls"
def binding (h : World) := ObjectBox.lookup h Delete.thisName

theorem incremented {h t} (hit : ClassDefault.increment h "calls" = some t) :
    ∃ x y, localCount h = some (.primitive (.number x)) ∧
      Compound.ArithmeticNumber.sum x (.ofNat 1) = some y ∧
      t = put h "calls" (.primitive (.number y)) := by
  obtain ⟨v,seen,next⟩ := unpack hit
  cases v with
  | primitive d =>
    cases d <;> first | cases next | skip
    obtain ⟨y,add,out⟩ := unpack next
    cases Option.some.inj out
    exact ⟨_,y,seen,add,rfl⟩
  | _ => cases next

theorem count_unchanged (h : World) (v : V) :
    binding (put h "calls" v) = binding h := rfl

theorem bound_unchanged (h : World) (v : V) :
    localCount (put h Delete.thisName v) = localCount h := rfl

structure Increment (h u : World) : Prop where
  values : ∃ x y, localCount h = some (.primitive (.number x)) ∧
    Compound.ArithmeticNumber.sum x (.ofNat 1) = some y ∧
    localCount u = some (.primitive (.number y))

structure Constructed (h : World) (proto i : ObjectId) (u : World) : Prop where
  absent : h.node i = none
  fresh : u.node i = some {prototype := some proto}
  retained : ∀ j o, h.node j = some o → u.node j = some o
  owner : binding u = binding h
  increment : Increment h u

theorem built_effect {h proto target i u}
    (read : Objects.Get plain.calls h target (key "prototype") (.object target) h.nodes.length
      (.normal (.object proto),h))
    (ran : ClassDefault.Built .count h [] target i u) :
    Constructed h proto i u := by
  obtain ⟨p,t,get,run⟩ := ran
  cases Option.some.inj ((Objects.get_iff.mp read).symm.trans (Objects.get_iff.mp get))
  obtain ⟨z,changed,out⟩ := unpack run
  cases Option.some.inj out
  obtain ⟨x,y,start,add,rfl⟩ := incremented changed
  let instanceObject : Object := {prototype := some proto}
  exact ⟨h.allocate_fresh instanceObject,h.node_allocate instanceObject,
    fun _ _ prior => Heap.allocate_preserves prior instanceObject,
    count_unchanged _ _,⟨x,y,start,add,rfl⟩⟩

theorem repeated_effect {f h callee proto i u old}
    (found : f.find.plan.lookup h = (.ok callee,h))
    (selected : callee = f.find.classes.base.ctor)
    (read : Objects.Get plain.calls h f.find.newTarget (key "prototype")
      (.object f.find.newTarget) h.nodes.length (.normal (.object proto),h))
    (allocated : ClassDefault.Built .count h [] f.find.newTarget i u)
    (ready : binding h = some (.object old)) (present : h.node old = some o) :
    invoke f h = (.stopped .bindThis .reference,u) ∧
    Increment h u ∧ binding u = some (.object old) ∧ u.node old = some o ∧
    u.node i = some {prototype := some proto} ∧ i ≠ old := by
  have done := built_effect read allocated
  have still := done.owner.trans ready
  refine ⟨repeated found selected allocated still,done.increment,still,
    done.retained _ _ present,done.fresh,?_⟩
  intro eq
  cases eq
  exact nomatch done.absent.symm.trans present

end JsProof.Test262.ArrowSuper

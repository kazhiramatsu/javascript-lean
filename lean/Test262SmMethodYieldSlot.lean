import Test262SmMethodYieldRead
import Test262GeneratorPause
import Test262SmClassReject

/-!
Object-literal methods are enumerable. The generator has an own prototype that inherits the shared next method. Allocate the receiver object before creating its method. Creating a suspended-start iterator evaluates no body instruction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmMethodYield
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

def fields (v : V) := Objects.Properties.Fields.full (.fresh v)

def put (h : Store) (i : Nat) (k : Key) (v : V) : Option Store := do
  let (.normal out,t) ← Objects.Properties.applyOne .object h i k (fields v) | none
  guard (HarnessSelf.equal out (.object i))
  pure t

def Written (h : Store) (i : Nat) (k : Key) (v : V) (t : Store) :=
  Objects.Properties.Applies .object h i k (fields v) (.normal (.object i),t)

theorem put_iff {h i k v t} : put h i k v = some t ↔ Written h i k v t := by
  constructor
  · intro ok
    obtain ⟨⟨c,u⟩,applyOne,ok⟩ := unpack ok
    cases c with
    | normal out =>
      obtain ⟨_,cmp,eq⟩ := unpack ok
      have same : out = .object i := (HarnessSelf.same_iff _ _).mp (guarded cmp)
      cases same
      cases eq
      exact Objects.Properties.applyOne_iff.mp applyOne
    | _ => cases ok
  · intro ok
    exact repack (Objects.Properties.applyOne_iff.mpr ok)
      (repack (held ((HarnessSelf.same_iff _ _).mpr rfl)) rfl)

def holder : Object := {prototype:=some 0}
def instancePrototype : Object := {prototype:=some 8}

def before (h : Store) := ((h.allocate holder).2.allocate instancePrototype).2

def definition (name : String) (arity proto : Nat) := fn 9 name arity [link proto true]

def payload (h : Store) (name : String) (arity : Nat) :=
  ((before h).allocate (definition name arity (h.nodes.length+1))).2

def methodId (h : Store) := (before h).nodes.length

def install (h : Store) (name : String) (arity : Nat) : Option Store := do
  let t ← put (payload h name arity) h.nodes.length (key name) (.object (methodId h))
  let () ← verify t h.nodes.length name (.object (methodId h))
  let () ← verify t (methodId h) "prototype" (.object (h.nodes.length+1))
  pure t

structure Installed (h : Store) (name : String) (arity : Nat) (t : Store) : Prop where
  fresh : (before h).node (methodId h) = none
  created : (payload h name arity).node (methodId h) =
    some (definition name arity (h.nodes.length+1))
  prototype : (payload h name arity).node (h.nodes.length+1) = some instancePrototype
  field : Written (payload h name arity) h.nodes.length (key name) (.object (methodId h)) t
  read : Indexed.read t h.nodes.length (key name) = some (.object (methodId h))
  genProto : Indexed.read t (methodId h) (key "prototype") = some (.object (h.nodes.length+1))

theorem install_iff {h name arity t} : install h name arity = some t ↔ Installed h name arity t := by
  constructor
  · intro ok
    obtain ⟨_,add,ok⟩ := unpack ok
    obtain ⟨⟨⟩,found,ok⟩ := unpack ok
    obtain ⟨⟨⟩,proto,done⟩ := unpack ok
    cases done
    refine ⟨(before h).allocate_fresh (definition name arity (h.nodes.length+1)),(before h).node_allocate _,?_,put_iff.mp add,
      verify_iff.mp found,verify_iff.mp proto⟩
    have hlen : (h.allocate holder).2.nodes.length = h.nodes.length + 1 := by
      simp only [Heap.allocate,List.length_append,List.length_cons,List.length_nil]
    exact Heap.allocate_preserves (by
      rw [← hlen]
      exact (h.allocate holder).2.node_allocate instancePrototype) _
  · intro ok
    exact repack (put_iff.mpr ok.field) (repack (verify_iff.mpr ok.read)
      (repack (verify_iff.mpr ok.genProto) rfl))

def openIterator (h : Store) (name : String) (arity : Nat) : Option (Nat × Store) := do
  let a ← install h name arity
  pure (a.allocate (SmClassConstruct.instanceObject (h.nodes.length+1)))

def Open (h : Store) (name : String) (arity i : Nat) (s : Store) :=
  ∃ t, Installed h name arity t ∧
    t.allocate (SmClassConstruct.instanceObject (h.nodes.length+1)) = (i,s) ∧
    t.node i = none ∧ s.node i = some (SmClassConstruct.instanceObject (h.nodes.length+1))

theorem opened_iff {h name arity i s} :
    openIterator h name arity = some (i,s) ↔ Open h name arity i s := by
  constructor
  · intro ok
    obtain ⟨t,created,done⟩ := unpack ok
    cases done
    exact ⟨t,install_iff.mp created,rfl,t.allocate_fresh (SmClassConstruct.instanceObject (h.nodes.length+1)),t.node_allocate _⟩
  · rintro ⟨_,created,eq,_⟩
    exact repack (install_iff.mpr created) (congrArg some eq)

end JsProof.Test262.SmMethodYield

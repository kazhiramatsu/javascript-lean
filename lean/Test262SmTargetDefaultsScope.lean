import Test262SmTargetDefaultsCopy

/-!
Instantiate the nested function twice, call the wrapper and then construct it. Restore the caller's receiver after the body and keep the first declaration in the modeled store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetDefaults
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Lexeme)
open AsyncSourceText (Token Stream Tokens take capture literal Definition stringify)
open GeneratorMeta (ascii unpack guarded repack V key flag num str fn hidden)
open FunctionNew (Store deny ordinary ordinaryFunction ordinaryPrototype)
open CallTarget (Frame getNewTarget)

-- Each invocation recreates the local declaration. When the wrapper
-- itself is constructed, the local ordinary call must not borrow its
-- newTarget.
structure Scope (strict : Bool) (outer : Frame) (g : Group) (h t : Store) : Prop where
  localBinding : ∃ p f u, Made h g.definition.params.id 1 p f u ∧
    Round strict [some outer] g p f u t

variable {strict : Bool} {outer : Frame} {g : Group} {h t : Store}

theorem Scope.extended (ok : Scope strict outer g h t) : Extends h t := by
  obtain ⟨_,_,_,fresh,ran⟩ := ok.localBinding
  exact fresh.extendsBefore.trans ran.extended

theorem scope_iff (ok : Ready h) :
    Group.ok g = true ↔ ∃ t, Scope strict outer g h t := by
  have newFn := made h g.definition.params.id 1
  constructor
  · intro yes
    obtain ⟨t,ran⟩ := (round_iff (strict:=strict) (outer:=[some outer])
      newFn.binding (ok.kept newFn.extendsBefore)).mp yes
    exact ⟨_,⟨⟨_,_,_,newFn,ran⟩⟩⟩
  · rintro ⟨_,ran⟩
    obtain ⟨_,_,_,fresh,round⟩ := ran.localBinding
    exact (round_iff fresh.binding (ok.kept fresh.extendsBefore)).mpr ⟨_,round⟩

abbrev invoked (strict : Bool) (wrapper : Nat) := CallTarget.call 0 strict wrapper .absent []
abbrev constructed (wrapper i : Nat) := CallTarget.enter wrapper wrapper [] (some i)

theorem independent (strict : Bool) (wrapper localId self : Nat) (parent : List (Option Frame)) :
    let w := constructed wrapper self
    getNewTarget (some w::parent) = some (.object wrapper) ∧
    getNewTarget (some (invoked strict localId)::some w::parent) = some .undef ∧
    getNewTarget (some (constructed localId self)::some w::parent) = some (.object localId) :=
  ⟨rfl,rfl,rfl⟩

structure Nested (strict : Bool) (g : Group) (p f : Nat) (h u t : Store) : Prop where
  call : Scope strict (invoked strict f) g h u
  build : Scope strict (constructed f u.nodes.length) g (u.allocate (receiver p)).2 t
  completion : FunctionNew.Base.Constructed deny (fun _ _ => some (.normal .undef,t)) 0 f 1 u
    (.normal (.object u.nodes.length),t)

variable {p f : Nat} {name : String} {u : Store}

theorem nested_iff (ok : Ready h) (active : Active h name 0 p f) :
    Group.ok g = true ↔ ∃ u t, Nested strict g p f h u t := by
  constructor
  · intro yes
    obtain ⟨u,call⟩ := (scope_iff (strict:=strict) (outer:=invoked strict f) ok).mp yes
    have start := ok.kept (call.extended.trans (extends_alloc (receiver p) _))
    obtain ⟨t,build⟩ := (scope_iff (strict:=strict) (outer:=constructed f u.nodes.length) start).mp yes
    exact ⟨_,_,⟨call,build,FunctionNew.Base.Constructed.entered
      (out:=(.normal .undef,t)) (active.kept call.extended).prototype rfl rfl⟩⟩
  · rintro ⟨u,t,obs⟩
    exact (scope_iff ok).mpr ⟨u,obs.call⟩

theorem Nested.result (ok : Nested strict g p f h u t) :
    u.node u.nodes.length = none ∧ t.node u.nodes.length = some (SmTargetDefaults.receiver p) :=
  ⟨u.allocate_fresh (receiver p),ok.build.extended _ _ (u.node_allocate _)⟩

theorem Nested.distinct (ok : Nested strict g p f h u t) :
    ∃ first second a b c d, Made h g.definition.params.id 1 a first b ∧
      Made (u.allocate (receiver p)).2 g.definition.params.id 1 c second d ∧ first ≠ second := by
  obtain ⟨q,first,r,madeFirst,ran⟩ := ok.call.localBinding
  obtain ⟨o,second,s,madeSecond,_⟩ := ok.build.localBinding
  have inLater := Heap.allocate_preserves (ran.extended _ _ madeFirst.binding.function) (receiver p)
  exact ⟨first,second,q,r,o,s,madeFirst,madeSecond,Ne.symm (madeSecond.distinct inLater)⟩

end JsProof.Test262.SmTargetDefaults

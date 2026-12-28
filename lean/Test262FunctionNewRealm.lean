import Test262FunctionNewConstruct
import ObjectLineage
import ObjectForInExact
import Test262DescriptorVerify

/-!
Two fresh identities model the function and its ordinary prototype. Omitted intrinsic keys are not queried or enumerable. Descriptor creation bypasses inherited setters. The existing ObjectLineage and ObjectForIn rules are used for isPrototypeOf and enumeration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionNew
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)

def ordinaryPrototype (id : ObjectId) : Object :=
  {prototype := some 0,properties := [hidden "constructor" (.object id) true]}

def ordinaryFunction (name : String) (arity proto : Nat) : Object :=
  fn 1 name arity [link proto true]

variable {S : Type}

/-- MakeConstructor creates *own* data descriptors even where an
inherited assignment would invoke a setter. The two fresh object
identities are reserved together, with the prototype allocated first. -/
def ordinary (h : Heap S) (name : String) (arity : Nat) : ObjectId × Heap S :=
  let (p,t) := h.allocate (ordinaryPrototype (h.nodes.length+1))
  t.allocate (ordinaryFunction name arity p)

theorem pair (h : Heap S) (name arity) :
    let (i,t) := ordinary h name arity
    let p := h.nodes.length
    i = p+1 ∧ h.node p = none ∧ h.node i = none ∧
    t.node p = some (ordinaryPrototype i) ∧ t.node i = some (ordinaryFunction name arity p) ∧
    (∀ j o, h.node j = some o → t.node j = some o) ∧ t.extra = h.extra := by
  let p := h.nodes.length
  let o := ordinaryPrototype (p+1)
  let t := (h.allocate o).2
  have length : t.nodes.length = p+1 := by
    change (h.nodes ++ [o]).length = _
    rw [List.length_append]
    rfl
  have second := t.node_allocate (ordinaryFunction name arity p)
  have absent := t.allocate_fresh (ordinaryFunction name arity p)
  have before := h.node_allocate o
  change t.node p = some o at before
  have first := Heap.allocate_preserves before (ordinaryFunction name arity p)
  refine ⟨length,h.allocate_fresh o,?_,?_,second,?_,rfl⟩
  · cases eq : h.node t.nodes.length with
    | none => exact eq
    | some v =>
      have kept := Heap.allocate_preserves eq o
      change t.node t.nodes.length = some v at kept
      exact nomatch absent.symm.trans kept
  · change (t.allocate _).2.node p = some (ordinaryPrototype t.nodes.length)
    rw [length]
    exact first
  · intro j _ prior
    exact Heap.allocate_preserves (Heap.allocate_preserves prior o) _

theorem metadata (i name arity p) :
    (ordinaryPrototype i).own (key "constructor") = some (.data (.object i) true false true) ∧
    (ordinaryFunction name arity p).own (key "prototype") =
      some (.data (.object p) true false false) ∧
    (ordinaryFunction name arity p).own (key "length") = some (.data (num arity) false false true) ∧
    (ordinaryFunction name arity p).own (key "name") = some (.data (str name) false false true) :=
  ⟨rfl,rfl,rfl,rfl⟩

def root : Object := {properties := [hidden "constructor" (.object 2) true]}
def functionParent := fn 0 "" 0 [hidden "constructor" (.object 3) true]

def base (s : S) : Heap S :=
  ⟨[root,functionParent,fn 1 "Object" 1 [link 0 false],fn 1 "Function" 1 [link 1 false]],s⟩

abbrev Store := Heap Unit
def start := base ()
def prepared (name : String) (arity : Nat := 0) := (ordinary start name arity).2
def deny : Calls Unit := fun _ _ _ h => (.typeError,h)
def noop : Base.Body Unit := fun _ h => some (.normal .undef,h)

theorem created_shape (name n) (call : Calls Unit) :
    let h := prepared name n
    Get call h 5 (key "length") (.object 5) 1 (.normal (num n),h) ∧
    Get call h 5 (key "prototype") (.object 5) 1 (.normal (.object 4),h) ∧
    Get call h 4 (key "constructor") (.object 4) 1 (.normal (.object 5),h) ∧
    Objects.Lineage.contains h 5 1 = some true ∧
    Objects.ForIn.Walk Objects.ForIn.still h (Objects.ForIn.start 4) [] h := by
  obtain ⟨c,p,l,_⟩ := metadata 5 name n 4
  exact ⟨⟨_,.own rfl l,.data⟩,⟨_,.own rfl p,.data⟩,⟨_,.own rfl c,.data⟩,
    rfl,Objects.ForIn.sound (fuel := 6) rfl⟩

theorem created_pair (x y : String) (n m : Nat) :
    let h := (ordinary (prepared x n) y m).2
    Get deny h 5 (key "length") (.object 5) 1 (.normal (num n),h) ∧
    Get deny h 7 (key "length") (.object 7) 1 (.normal (num m),h) ∧
    Objects.Lineage.contains h 5 1 = some true ∧ Objects.Lineage.contains h 7 1 = some true :=
  ⟨Objects.get_iff.mpr rfl,Objects.get_iff.mpr rfl,rfl,rfl⟩

end JsProof.Test262.FunctionNew

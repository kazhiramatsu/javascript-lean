import Test262FunctionReturnWorld

/-!
A primitive return ignores every following statement. An object return overrides the receiver after its first write. Both results use the complete constructor algorithm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionReturn
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open FunctionNew (ordinary base dataAt Form)
open Values (Text)

open FunctionNew
open ReturnFlow (leave)
open BlockAbrupt (follow)

def primitiveHead (arg value : V) (i : ObjectId) :=
  follow (write i "foo" arg) (leave value)

def returning (first value : V) (tail : ObjectId → TryFlow.Action World V) : Base.Body State :=
  Base.returned (fun i => follow (primitiveHead first value i) (tail i))

def saved (a : V) := dataAt (initial (setup "__func" 1)) 6 "foo" a true

/-- Neither the tail nor the primitive operand affects the selected
receiver. In particular the tail may contain a write, throw or return. -/
theorem short (a : V) (d : Values.Datum) (tail) :
    create (setup "__func" 1) (returning a (.primitive d) tail) =
      some (.normal (.object 6),saved a) :=
  early (first := primitiveHead a (.primitive d)) (later := tail) rfl

def stop (strict : Bool) (x y : V) (d : Values.Datum) :=
  let f := enter strict ["arg"] [x,y]
  returning (f.get "arg" |>.getD .undef) (.primitive d) (fun i => write i "bar" (f.argument 1))

theorem stopped (strict x y d) :
    create (setup "__func" 1) (stop strict x y d) = some (.normal (.object 6),saved x) ∧
    readAt (saved x) 6 "foo" = some x ∧ readAt (saved x) 6 "bar" = some .undef := by
  exact ⟨short x d (fun i => write i "bar" ((enter strict ["arg"] [x,y]).argument 1)),rfl,rfl⟩

def literalReturn (f : Frame) (b : V) : TryFlow.Action World V := fun h => do
  let (i,t) := h.allocate {prototype := some 0,properties := [(key "second",.fresh b)]}
  let env := f.assign "__obj" (.object i)
  pure (.returned (← env.get "__obj"),t)

def replacement (strict : Bool) (x y : V) : Base.Body State :=
  let f := enter strict ["arg1","arg2"] [x,y]
  Base.returned (fun i => follow (write i "first" ((f.get "arg1").getD .undef))
    (literalReturn f ((f.get "arg2").getD .undef)))

def afterFirst (x : V) := dataAt (initial (setup "__func" 2)) 6 "first" x true
def discarded (x y : V) := ((afterFirst x).allocate
  {prototype := some 0,properties := [(key "second",.fresh y)]}).2

/-- The allocation of the receiver and the first write are retained
in the heap even though the caller observes a different identity. -/
theorem replaces (strict x y) :
    create (setup "__func" 2) (replacement strict x y) = some (.normal (.object 7),discarded x y) ∧
    readAt (discarded x y) 6 "first" = some x ∧ readAt (discarded x y) 7 "first" = some .undef ∧
    readAt (discarded x y) 7 "second" = some y ∧
    Objects.Lineage.contains (discarded x y) 7 4 = some false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def parts (h : World) (i : ObjectId) (a b : String) : Option (V × V) := do
  pure (← readAt h i a,← readAt h i b)

def probe (n : Nat) (body : Base.Body State) (a b : String) : Option (V × V) := do
  let (.normal (.object i),h) ← create (setup "__func" n) body | none
  parts h i a b

theorem outputs (strict x y d) :
    probe 1 (stop strict x y d) "foo" "bar" = some (x,.undef) ∧
    probe 2 (replacement strict x y) "first" "second" = some (.undef,y) := ⟨rfl,rfl⟩

end JsProof.Test262.FunctionReturn

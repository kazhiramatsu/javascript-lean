import Test262KeyedShapeAccessor

/-!
A call with undefined NewTarget fails after argument evaluation. A
reflective check constructs the empty ordinary target, not the newTarget.
A failed direct construction of an iterator method becomes a TypeError
only after the preceding collection construction has succeeded.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable (Brand Initial)
open GeneratorMeta (Probe)
open ObjectBox (World)

open Constructors (Callable Constructible isConstructor reflectConstructGate HelperReturns)

def newTarget {α : Type} (h : World) (b : Brand) (target : Option ObjectId)
    (body : Brand → ObjectId → Option (Outcome ObjectBox.State α)) :
    Option (Outcome ObjectBox.State α) :=
  match target with
  | none => some (.typeError,h)
  | some id => body b id

theorem before_allocation {α : Type} (h : World) (b : Brand)
    (body : Brand → ObjectId → Option (Outcome ObjectBox.State α)) :
    newTarget h b none body = some (.typeError,h) := rfl

def ordinary (b : Brand) (s : KeyedTable.State) (a : Initial) : Option KeyedTable.State := do
  let (_,t) ← KeyedTable.input s a
  let (.typeError,_) ← newTarget (α := Unit) t.heap b none (fun _ _ => none) | none
  return t

def Ordinary (b : Brand) (s t : KeyedTable.State) (a : Initial) :=
  ∃ arg, KeyedTable.input s a = some (arg,t) ∧
    ∀ body : Brand → ObjectId → Option (Outcome ObjectBox.State Unit),
      newTarget t.heap b none body = some (.typeError,t.heap)

def direct (b : Brand) (x y : Initial) : Option Unit := do
  let t ← ordinary b initial x
  let _ ← ordinary b t y
  return ()

def Direct (b : Brand) (x y : Initial) := ∃ t z, Ordinary b initial t x ∧ Ordinary b t z y

def entry (b : Brand) : JsProof.Test262.Properties.Method :=
  let name := if b.paired then "entries" else "values"
  ⟨[b.label,"prototype"],name,name,0⟩

inductive Target where
  | collection (b : Brand)
  | method (b : Brand)

def capability : Target → Callable
  | .collection _ => .ordinary
  | .method b => .method (entry b)

def helper (target : Target) : Bool :=
  match reflectConstructGate .ordinary (capability target) with
  | .proceed => true
  | _ => false

def probe (b : Brand) : Option Unit := do
  let (id,_) ← KeyedTable.allocate realm [] (KeyedTable.ctor b)
  guard (realm.node id).isNone

def Reflected (b : Brand) :=
  HelperReturns (capability (.collection b)) true ∧ PrimitiveConstruct.EmptyArguments ∧
  ∃ i t, KeyedTable.Allocated realm (KeyedTable.ctor b) i t ∧ realm.node i = none

def positive (b : Brand) (expected : Bool) (a : Initial) : Option Unit := do
  guard (decide (helper (.collection b) = expected))
  probe b
  let _ ← KeyedTable.construct initial (.direct b) a
  return ()

def Positive (b : Brand) (expected : Bool) (a : Initial) :=
  Reflected b ∧ expected = true ∧ ∃ v t, KeyedTable.Constructed initial (.direct b) a v t

def methodValue (b : Brand) : V := .object (KeyedIterator.method b (KeyedIterator.defaultView b))

def standard (b : Brand) (expected : Bool) (a : Initial) : Option Unit := do
  guard (!b.weak)
  KeyedTable.verifyRead realm (KeyedTable.proto b) iterator (methodValue b)
  guard (decide (helper (.method b) = expected))
  let (.object id,t) ← KeyedTable.construct initial (.direct b) a | none
  KeyedTable.verifyRead t.heap id iterator (methodValue b)
  guard (!isConstructor (capability (.method b)))

def Standard (b : Brand) (expected : Bool) (a : Initial) :=
  b.weak = false ∧ ClassBoxed.Data realm (KeyedTable.proto b) iterator (methodValue b) ∧
  HelperReturns (capability (.method b)) expected ∧
  ∃ id t, KeyedTable.Constructed initial (.direct b) a (.object id) t ∧
    ClassBoxed.Data t.heap id iterator (methodValue b) ∧ ¬ Constructible (capability (.method b))

variable {s t : KeyedTable.State} {a x y : Initial} {b : Brand} {e : Bool}

theorem ordinary_sound (ok : ordinary b s a = some t) : Ordinary b s t a := by
  obtain ⟨⟨_,_⟩,got,done⟩ := unpack ok
  cases done
  exact ⟨_,got,before_allocation _ _⟩

theorem direct_sound (ok : direct b x y = some ()) : Direct b x y := by
  obtain ⟨_,first,rest⟩ := unpack ok
  obtain ⟨_,second,_⟩ := unpack rest
  exact ⟨_,_,ordinary_sound first,ordinary_sound second⟩

theorem reflected (ok : probe b = some ()) : Reflected b := by
  obtain ⟨⟨_,_⟩,allocated,fresh⟩ := unpack ok
  exact ⟨.constructed rfl,PrimitiveConstruct.empty_arguments,_,_,KeyedTable.allocate_iff.mp allocated,
    Option.isNone_iff_eq_none.mp (guarded fresh)⟩

theorem positive_sound (ok : positive b e a = some ()) : Positive b e a := by
  obtain ⟨_,check,rest⟩ := unpack ok
  obtain ⟨⟨⟩,valid,rest⟩ := unpack rest
  obtain ⟨⟨_,_⟩,built,_⟩ := unpack rest
  exact ⟨reflected valid,(of_decide_eq_true (guarded check)).symm,_,_,KeyedTable.construct_iff.mp built⟩

theorem standard_sound (ok : standard b e a = some ()) : Standard b e a := by
  obtain ⟨_,strong,rest⟩ := unpack ok
  obtain ⟨⟨⟩,proto,rest⟩ := unpack rest
  obtain ⟨_,check,rest⟩ := unpack rest
  obtain ⟨⟨v,_⟩,made,tail⟩ := unpack rest
  cases v <;> try cases tail
  obtain ⟨⟨⟩,read,_⟩ := unpack tail
  have answer : false = e := of_decide_eq_true (guarded check)
  cases answer
  exact ⟨(Bool.not_eq_true' _).mp (guarded strong),KeyedTable.verify_iff.mp proto,
    Constructors.helper_false _,_,_,KeyedTable.construct_iff.mp made,KeyedTable.verify_iff.mp read,
    Constructors.method_not_constructor _⟩
end JsProof.Test262.KeyedShape

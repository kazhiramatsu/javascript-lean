import Test262WeakConstructRead

/-!
The positive helper allocates a different object, records a fresh
identity, and propagates its heap to the following new expression.
In the negative case ordinary method lookup and argument evaluation
precede the actual direct-construction TypeError.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakConstruct
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (V Store key str flag num unpack repack guarded)
open WeakLife (Brand Operand proto eval)
open KeyedTable (State verifyRead)
open Weak (Action Frame)
open Constructors (Callable Constructible isConstructor reflectConstructGate HelperReturns)

def initial := WeakLife.initial

def reflected (b : Brand) : Option State := do
  guard (WeakLife.callable initial (.object (WeakLife.ctor b)))
  let (_,h) ← KeyedTable.allocate initial.heap [] (WeakLife.ctor b)
  return {initial with heap := h}

def Reflected (b : Brand) (s : State) :=
  WeakLife.callable initial (.object (WeakLife.ctor b)) = true ∧
  HelperReturns .ordinary true ∧ PrimitiveConstruct.EmptyArguments ∧
  ∃ id h, KeyedTable.Allocated initial.heap (WeakLife.ctor b) id h ∧
    initial.heap.node id = none ∧ s = {initial with heap := h}

def positive (b : Brand) (expected : Bool) (arg : Operand) : Option Unit := do
  let s ← reflected b
  guard expected
  let (frame,_) ← WeakLife.plan s (.normal (.construct b true arg))
  guard (Weak.check {} [frame])

def Positive (b : Brand) (expected : Bool) (arg : Operand) :=
  ∃ s frame z, Reflected b s ∧ expected = true ∧
    WeakLife.Planned s frame z (.normal (.construct b true arg)) ∧ Weak.Guaranteed [frame]

def entry : JsProof.Test262.Properties.Method :=
  ⟨["FinalizationRegistry","prototype"],"unregister","unregister",1⟩

def setup (x token : String) : List WeakLife.Command :=
  [.assign false x (.construct .registry true .closure),
   .assign false token (.plain (.leaf .blank)),
   .normal (.invoke (.direct x .register) [.leaf (.localVar token)])]

def notConstructor (s : State) (x token : String) : Option Unit := do
  let i ← KeyedTable.bound s x
  WeakLife.methodRead s i .unregister
  let _ ← eval s (.leaf (.localVar token))
  guard (!isConstructor (.method entry))

def NotConstructor (s : State) (x token : String) :=
  ∃ i v t, ObjectBox.lookup s.heap x = some (.object i) ∧ WeakLife.MethodRead s i .unregister ∧
    WeakLife.Evaluated s v t (.leaf (.localVar token)) ∧ ¬Constructible (.method entry)

def negative (expected : Bool) (x token : String) : Option Unit := do
  let (v,t) ← eval initial (.detached .unregister)
  guard (WeakLife.callable t v)
  guard (!expected)
  let (frames,s) ← WeakLife.frames t (setup x token)
  guard (Weak.check {} frames)
  notConstructor s x token

def Negative (expected : Bool) (x token : String) :=
  ∃ v t frames s, WeakLife.Evaluated initial v t (.detached .unregister) ∧
    WeakLife.callable t v = true ∧ HelperReturns (.method entry) expected ∧
    WeakLife.Plans t (setup x token) frames s ∧ Weak.Guaranteed frames ∧ NotConstructor s x token

variable {b : Brand} {expected : Bool} {arg : Operand} {s : State} {x token : String}

theorem reflected_sound (ok : reflected b = some s) : Reflected b s := by
  obtain ⟨_,call,more⟩ := unpack ok
  obtain ⟨⟨_,_⟩,created,done⟩ := unpack more
  cases done
  have alloc := KeyedTable.allocate_iff.mp created
  refine ⟨guarded call,.constructed rfl,PrimitiveConstruct.empty_arguments,_,_,alloc,?_,rfl⟩
  obtain ⟨p,_,fresh⟩ := alloc
  cases fresh
  exact initial.heap.allocate_fresh (Boxing.blank p)

theorem positive_sound (ok : positive b expected arg = some ()) : Positive b expected arg := by
  obtain ⟨_,probe,more⟩ := unpack ok
  obtain ⟨_,yes,more⟩ := unpack more
  obtain ⟨⟨_,_⟩,called,valid⟩ := unpack more
  exact ⟨_,_,_,reflected_sound probe,guarded yes,WeakLife.planned called,
    Weak.guaranteed_iff.mp (guarded valid)⟩

theorem not_constructor (ok : notConstructor s x token = some ()) : NotConstructor s x token := by
  obtain ⟨_,target,more⟩ := unpack ok
  obtain ⟨⟨⟩,read,more⟩ := unpack more
  obtain ⟨⟨_,_⟩,arg,_⟩ := unpack more
  exact ⟨_,_,_,WeakLife.known target,KeyedTable.verify_iff.mp read,
    WeakLife.evaluated arg,Constructors.method_not_constructor entry⟩

theorem negative_sound (ok : negative expected x token = some ()) : Negative expected x token := by
  obtain ⟨⟨_,_⟩,selected,more⟩ := unpack ok
  obtain ⟨_,call,more⟩ := unpack more
  obtain ⟨_,answer,more⟩ := unpack more
  obtain ⟨⟨_,_⟩,planned,more⟩ := unpack more
  obtain ⟨_,valid,rejected⟩ := unpack more
  cases (Bool.not_eq_true' _).mp (guarded answer)
  exact ⟨_,_,_,_,WeakLife.evaluated selected,guarded call,Constructors.helper_false _,
    WeakLife.compiled planned,Weak.guaranteed_iff.mp (guarded valid),not_constructor rejected⟩
end JsProof.Test262.WeakConstruct

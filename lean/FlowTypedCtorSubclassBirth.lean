import FlowClassSuperDirect
import FlowTypedCtorBackedFile
import FlowLinearOptional
import Test262TypedCtorSubclass

/-! The derived constructor forwards its actual argument and keeps its
own identity as newTarget. Read the throwing getter in an independent
observation. The actual construction never performs that read. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorSubclassComposition
open TypedCtorSubclass
open Heritage (World)
open Classes (Installed)
open DataViewFlow (Trace)
open Flow.Linear (Code machine expansion effect fetch sequence)
open TypedIntrinsic (Read trace_iff dispatch dispatches)
open GeneratorMeta (V)
variable {p : TypedCtorSubclass.Program} {w t : World} {c : Installed} {g i n : Nat}

def declare : Code Unit (World × Installed × Nat) :=
  fetch (ClassNative.prepare "ArrayBuffer" "GrossBuffer" (.buffer false)) fun w =>
  fetch (Heritage.bodyFor w "GrossBuffer") fun decl =>
  fetch (w.heap.node decl.1.ctor) fun target =>
    let (getter,h) := w.heap.allocate {}
    let t := h.setNode decl.1.ctor (target.put speciesKey (.accessor (some getter) none false true))
    .done ({w with heap:=t},decl.1,getter)

theorem declaration_effect : effect declare () = prepare.map (fun r => (r,())) := by
  rw [declare,prepare]
  rw [Option.bind_eq_bind,Option.map_bind]
  apply Flow.Linear.lookup_eq
  intro w
  dsimp only [Function.comp_apply]
  rw [Option.bind_eq_bind,Option.map_bind]
  apply Flow.Linear.lookup_eq
  rintro ⟨cls,_⟩
  dsimp only [Function.comp_apply]
  rw [Option.bind_eq_bind,Option.map_bind]
  apply Flow.Linear.lookup_eq
  intro target
  rfl

theorem declaration_iff : Trace declare () (w,c,g) () ↔ prepare = some (w,c,g) := by
  rw [Trace,Flow.Linear.trace_iff,declaration_effect]
  cases prepare <;> constructor <;> intro eq <;> cases eq <;> rfl

def Super (n : Nat) (w : World) (c : Installed) (i : Nat) (t : World) :=
  ∃ status state, Trace
    (Flow.Constructor.direct (Heritage.operations c.ctor w.root.ctor (.natural n)) c.ctor)
    {world:=w} status state ∧ Heritage.close (status,state) = (.ok i,t)

theorem super_iff : Super n w c i t ↔
    ∃ receipt, SuperCall.Evaluates (Heritage.operations c.ctor w.root.ctor (.natural n))
      c.ctor {world:=w} receipt ∧ Heritage.close receipt = (.ok i,t) := by
  exact ⟨fun ⟨x,u,ran,ok⟩ => ⟨(x,u),Flow.Constructor.direct_iff.mp ran,ok⟩,
    fun ⟨⟨x,u⟩,ran,ok⟩ => ⟨x,u,Flow.Constructor.direct_iff.mpr ran,ok⟩⟩

def tail (armed : Bool) (i : Nat) : Code (Objects.Heap Classes.Memory) (Objects.Completion V) :=
  if armed then
    .read fun h => .write (h.allocate {}).2 (.done (.throwValue (.object (h.allocate {}).1)))
  else .done (.normal (.object i))

def Returned (armed : Bool) (i : Nat) (w : World) (r : Objects.Outcome Classes.Memory V) :=
  Trace (tail armed i) w.heap r.1 r.2

theorem returned_iff {armed : Bool} {r : Objects.Outcome Classes.Memory V} :
    Returned armed i w r ↔ tailCall armed i w = r := by
  rw [Returned,Trace,Flow.Linear.trace_iff]
  cases armed <;> exact Option.some.injEq .. |>.to_iff

structure Born (n : Nat) (w : World) (c : Installed) (g i : Nat) (t : World) : Prop where
  declaration : Trace declare () (w,c,g) ()
  base : w.base = .buffer false
  getter : Read (abrupt g) w.heap c.ctor speciesKey 1 (didThrow w).1 (didThrow w).2
  original : Heritage.fromConstructor w.heap c.ctor = some c.proto
  call : Super n w c i t
  fresh : w.heap.node i = none
  brands : Objects.Reach t.heap i c.proto ∧ Objects.Reach t.heap i w.root.proto
  parent : t.births = (i,.buffer false n)::w.births
  returned : Returned false i t (.normal (.object i),t.heap)
  blocked : Returned true i t (didThrow t)

theorem born_iff : Born n w c g i t ↔ Birth n w c g i t := by
  constructor
  · intro b
    exact ⟨declaration_iff.mp b.declaration,b.base,trace_iff.mp b.getter,b.original,
      super_iff.mp b.call,b.fresh,b.brands,b.parent,returned_iff.mp b.returned,
      returned_iff.mp b.blocked⟩
  · intro b
    exact ⟨declaration_iff.mpr b.declaration,b.base,trace_iff.mpr b.getter,b.original,
      super_iff.mpr b.superCall,b.fresh,b.brands,b.parent,returned_iff.mpr b.returned,
      returned_iff.mpr b.blocked⟩

end JsProof.Test262.TypedCtorSubclassComposition

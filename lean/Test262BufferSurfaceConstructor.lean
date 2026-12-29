import Test262BufferSurfaceDescriptor
import Test262BufferBuild

/-!
Reach the selected method through an ordinary instance, and distinguish the helper and the actual new expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferSurface
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock
open JsProof.Test262.GeneratorMeta (World key str num flag fn hidden objectProto functionProto)
open BufferBrand (proto callee initial field)
open JsProof.Test262.GeneratorMeta (Store V poisonCall unpack repack guarded writeCheck deleteCheck)

def entry (m : Method) : Properties.Method :=
  ⟨["ArrayBuffer","prototype"],m.name,m.title,m.arity⟩

def fresh (m : Method) :=
  (initial m .ctor).fresh .plain {prototype := some proto}

def request (n : Nat) : Build.Request := {shared := false,length := .primitive (.number (.ofNat n))}

/-- Reflect.construct in isConstructor rejects its newTarget. The Script's
new expression uses the same function through an instance's prototype. -/
structure Rejected (m : Method) (n : Nat) (t : Store) : Prop where
  method : m ≠ .getter
  property : Get poisonCall (initial m .ctor).heap proto (key m.name) (.object proto) 1
    (.normal (.object callee),(initial m .ctor).heap)
  checked : Constructors.HelperReturns (.method (entry m)) false
  negated : Constructors.Probe.negated.asserted false
  created : ∃ block u, Build.Created Build.bounded (request n) (.ok block,u) ∧
    block.slots = .array n none
  inherited : Get poisonCall (fresh m).2.heap (fresh m).1 (key m.name) (.object (fresh m).1) 2
    (.normal (.object callee),(fresh m).2.heap)
  invalid : ¬ Constructors.Constructible (.method (entry m))
  caught : ∃ e, (fresh m).2.constructError callee = some e ∧
    e.reason = .nonConstructor callee ∧ e.final.heap = t

def reject (m : Method) (n : Nat) : Option Store := do
  guard (m != .getter)
  let (.ok block,_) ← Build.create Build.bounded (request n) | none
  guard (decide (block.slots = .array n none))
  let e ← (fresh m).2.constructError callee
  return e.final.heap

theorem reject_iff : reject m n = some t ↔ Rejected m n t := by
  constructor
  · intro yes
    rw [reject] at yes
    obtain ⟨_,method,a⟩ := unpack yes
    have meth : m ≠ .getter := by
      intro eq
      subst m
      cases method
    obtain ⟨⟨r,u⟩,created,b⟩ := unpack a
    cases r with
    | error => cases b
    | ok block =>
      obtain ⟨_,slot,c⟩ := unpack b
      obtain ⟨e,denied,d⟩ := unpack c
      cases d
      refine ⟨meth,?_,Constructors.helper_false _,Constructors.Probe.asserts_false _,
        ⟨block,u,Build.create_iff.mp created,of_decide_eq_true (guarded slot)⟩,?_,
        Constructors.method_not_constructor _,e,denied,?_,rfl⟩
      · cases m with
        | getter => exact (meth rfl).elim
        | slice | transfer => exact get_iff.mpr rfl
      · cases m with
        | getter => exact (meth rfl).elim
        | slice | transfer => exact get_iff.mpr rfl
      · rw [GeneratorMeta.World.constructError] at denied
        obtain ⟨_,_,done⟩ := unpack denied
        cases done
        rfl
  · intro ok
    obtain ⟨block,u,created,slot⟩ := ok.created
    obtain ⟨e,denied,_,rfl⟩ := ok.caught
    rw [reject]
    apply repack (x := ()) _
    · apply repack (Build.create_iff.mpr created)
      apply repack (x := ()) _
      · exact repack denied rfl
      · rw [slot,decide_eq_true rfl]; rfl
    · have meth := ok.method
      cases m with
      | getter => exact (meth rfl).elim
      | slice | transfer => rfl

end JsProof.Test262.BufferSurface

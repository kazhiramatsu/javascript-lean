import Test262SmSuperPrimitiveGet

/-!
Actual Get calls the inherited accessor with the explicit argument. The construction receiver participates in ordinary method lookup only. Both class methods are strict independently of the surrounding Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperPrimitive
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration

def calls : Calls Unit := fun f recv args h =>
  match f,args with
  | 13,[] => (.normal recv,h)
  | _,_ => (.typeError,h)
def ops := { hooks with calls:=calls }
def index (e : Bool) := if e then constant (.primitive (.text (ascii "prop_this")))
                           else constant (str "prop_this")

structure Forward (h : Store) (e : Bool) (recv : V) : Prop where
  created : Constructed h
  newThis : (step h).node h.nodes.length = some (receiver 14)
  found : Finds (step h) h.nodes.length (name e) (idOf e) 2
  intrinsic : Finds (step h) (idOf e) "call" 10 2
  methodThis : ∀ box global, ArrayCallback.bindThis box global true (step h) recv = some (recv,step h)
  getter : Get calls (step h) 11 prop recv 1 (.normal recv,step h)
  getterThis : ∀ box global, ArrayCallback.BindsThis box global (step h) true recv recv (step h)
  inherited : SuperRef.evaluate ops 14 (constant recv) (index e) (step h) =
    some (.normal recv,step h)

variable {p : Program} {h : Store}

theorem Stable.forward (s : Stable p h) (e : Bool) (recv : V) : Forward h e recv := by
  have own : home.own (key (name e)) = some (ClassDefinition.method (idOf e)) := by
    cases e <;> rfl
  have obj : (step h).node h.nodes.length = some (receiver 14) := h.node_allocate _
  have called : Finds (step h) (idOf e) "call" 10 2 := by
    cases e <;> exact ⟨_,.parent (s.keep.methods _) rfl rfl (.own s.keep.intrinsic rfl),.data⟩
  have inner : Get calls (step h) 11 prop recv 1 (.normal recv,step h) :=
    ⟨_,.own s.keep.getter rfl,.getter⟩
  refine ⟨s.construct,obj,⟨_,.parent obj rfl rfl (.own s.keep.proto own),.data⟩,
    called,fun _ _ => rfl,inner,fun _ _ => .exactValue,?_⟩
  let raw := SmSuperHome.raw 11 "prop_this" recv
  have key : index e = constant (str "prop_this") := by cases e <;> rfl
  have r : SuperRef.resolve 14 (constant recv) (index e) (step h) = some (.normal raw,step h) := by
    rw [key]
    exact SuperRef.resolved.mpr ⟨_,home,rfl,rfl,s.keep.proto,rfl⟩
  have next : SuperRef.read ops (step h) raw =
      some (.normal (SmSuperHome.location 11 "prop_this" recv,recv),step h) :=
    SuperRef.normal_read.mpr ⟨11,_,prop,_,rfl,rfl,
      ⟨_,Search.mono (.own s.keep.getter rfl)
        (Nat.lt_of_le_of_lt (Nat.zero_le _) (Heap.node_lt s.keep.getter)),.getter⟩,rfl⟩
  unfold SuperRef.evaluate
  rw [r]
  change Compound.chain (SuperRef.read ops (step h) raw) _ = _
  rw [next]
  rfl

theorem Stable.nullish (s : Stable p h) (e : Bool) (box : Assign.Boxing Unit) (global : Nat) :
    Forward h e .undef ∧ ArrayCallback.bindThis box global false (step h) .undef =
      some (.object global,step h) ∧
    Forward h e (.primitive .null) ∧
      ArrayCallback.bindThis box global false (step h) (.primitive .null) = some (.object global,step h) :=
  ⟨s.forward e _,rfl,s.forward e _,rfl⟩

end JsProof.Test262.SmSuperPrimitive

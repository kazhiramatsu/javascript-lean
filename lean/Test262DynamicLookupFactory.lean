import Test262DynamicLookupHeap

/-! The call method forwards its receiver unchanged. The Function
intrinsic ignores thisArg, compiles the text and allocates a new pair of
prototype and function objects with a saved body. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicLookup
open Objects
open Values (Text)
open DescriptorScripts (V root prototypeKey)
open FunctionGate (proto functionId methodId)
open BoundInvocation (key)

def instanceProto (h : World) : Object :=
  { prototype := some root
    properties := [(key "constructor",DynamicFunction.constructorDesc (h.nodes.length + 1))] }

def allocate (h : World) (b : Body) : ObjectId × World :=
  let (p,u) := h.allocate (instanceProto h)
  let (i,t) := u.allocate (DynamicMetadata.body p)
  (i,{t with extra := (i,b) :: t.extra})

variable {h t : World} {i j : ObjectId} {v : V} {k : Key} {src : Text}

theorem fresh (h : World) (b : Body) :
    (allocate h b).2.node (allocate h b).1 = some (DynamicMetadata.body h.nodes.length) ∧
    (allocate h b).2.extra.lookup (allocate h b).1 = some b := by
  refine ⟨Heap.node_allocate (h.allocate (instanceProto h)).2 _,?_⟩
  change (((allocate h b).1,b) :: h.extra).lookup (allocate h b).1 = some b
  rw [List.lookup_cons,show ((allocate h b).1 == (allocate h b).1) = true from Nat.beq_refl _]

theorem retained {o : Object} (old : h.node i = some o) (b : Body) :
    (allocate h b).2.node i = some o :=
  Heap.allocate_preserves (Heap.allocate_preserves old (instanceProto h))
    (DynamicMetadata.body h.nodes.length)

theorem stable {n : Nat} (ok : Get inert h i k (.object i) n (.normal v,t)) : t = h := by
  obtain ⟨_,_,read⟩ := ok
  have unchanged : ∀ d, Read inert h (.object i) d (.normal v,t) → t = h := by
    intro d got
    cases got <;> rfl
  exact unchanged _ read

def resolves (h : World) (i : ObjectId) (k : Key) (j : ObjectId) : Bool :=
  match Objects.get inert h i k (.object i) 2 with
  | some (.normal (.object r),_) => r == j
  | _ => false

theorem resolves_iff : resolves h i k j = true ↔
    Get inert h i k (.object i) 2 (.normal (.object j),h) := by
  constructor
  · unfold resolves
    split
    · next r t eq =>
      intro hit
      cases Nat.eq_of_beq_eq_true hit
      have proof := get_iff.mpr eq
      cases stable proof
      exact proof
    · intro no; cases no
  · intro ok
    rw [resolves,get_iff.mp ok]
    exact Nat.beq_refl _

def enabled (_ : World) (i : ObjectId) := i == functionId

def invoke : FunctionDispatch.Invoke State := fun h i _this args => do
  guard (i == functionId)
  let [.primitive (.text s)] := args | none
  let b ← compile s
  guard (resolves h i prototypeKey proto)
  let (j,t) := allocate h b
  return (.normal (.object j),t)

def dispatch (h : World) (receiver : V) (src : Text) :=
  FunctionDispatch.run enabled (fun _ _ => none) invoke h receiver
    (.call [.primitive (.text src)]) (.object functionId)

theorem forwarded (receiver : V) : dispatch h receiver src = some (.normal v,t) ↔
    FunctionDispatch.Forwarded (fun _ _ => none) invoke h functionId receiver
      (.call [.primitive (.text src)]) (.normal v,t) :=
  FunctionDispatch.callable rfl

def factory (h : World) (receiver : V) (src : Text) : Option (Outcome State V) := do
  guard (resolves h functionId (key "call") (methodId .call))
  dispatch h receiver src

theorem ignored (first second : V) : factory h first src = factory h second src := rfl

def Created (h : World) (receiver : V) (src : Text) (v : V) (t : World) : Prop :=
  Get inert h functionId (key "call") (.object functionId) 2
    (.normal (.object (methodId .call)),h) ∧
  FunctionDispatch.Forwarded (fun _ _ => none) invoke h functionId receiver
    (.call [.primitive (.text src)]) (.normal v,t) ∧
  ∃ b, Compiled src b ∧
    Get inert h functionId prototypeKey (.object functionId) 2 (.normal (.object proto),h) ∧
    v = .object (allocate h b).1 ∧ t = (allocate h b).2

theorem factory_iff {receiver : V} :
    factory h receiver src = some (.normal v,t) ↔ Created h receiver src v t := by
  constructor
  · intro ok
    obtain ⟨seen,done⟩ := DescriptorScripts.guard_then.mp ok
    refine ⟨resolves_iff.mp seen,(forwarded receiver).mp done,?_⟩
    change invoke h functionId receiver [.primitive (.text src)] = some (.normal v,t) at done
    obtain ⟨_,rest⟩ := DescriptorScripts.guard_then.mp done
    obtain ⟨b,formed,after⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨protoRead,eq⟩ := DescriptorScripts.guard_then.mp after
    cases eq
    exact ⟨b,compile_iff.mp formed,resolves_iff.mp protoRead,rfl,rfl⟩
  · intro proof
    exact DescriptorScripts.guard_then.mpr
      ⟨resolves_iff.mpr proof.1,(forwarded receiver).mpr proof.2.1⟩

end JsProof.Test262.DynamicLookup

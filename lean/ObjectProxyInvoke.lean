import ObjectProxyForwardRun
import ObjectArrayCreate
import ObjectBoundConstruct

/-!
ECMA-262 2025 §§10.5.12–13. The target shape is a precondition:
these internal methods exist only when the original target already
had them at ProxyCreate. An absent trap forwards the full arguments
including the original receiver or newTarget. A selected trap instead
receives a fresh, writable arguments array and the captured handler
as its receiver. A constructor trap returning a primitive fails
after all callback effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Proxies.Forward
open Values

variable {S : Type}

open BoundForward (Call Build)
open Assign (indexKey)

structure Machine (S : Type) where
  links : Links S
  getApply : Lookup S
  getConstruct : Lookup S
  call : Call S
  build : Build S
  trap : Call S
  arrayPrototype : ObjectId

def listObject (proto : ObjectId) (args : List Value) :=
  Arrays.build (some proto) args.length (args.map some)

def listSite (h : Heap S) (proto : ObjectId) (args : List Value) :=
  h.allocate (listObject proto args)

def Arguments (h : Heap S) (proto : ObjectId) (args : List Value) (id : ObjectId) (t : Heap S) : Prop :=
  h.node id = none ∧ t.node id = some (listObject proto args) ∧
    Arrays.lengthOf (listObject proto args) = some (args.length,true) ∧
    (∀ i, i < args.length →
      (listObject proto args).own (indexKey i) =
        (Arrays.slot (args.map some) i).map Descriptor.fresh) ∧
    (∀ j obj, h.node j = some obj → t.node j = some obj)

theorem arguments (h : Heap S) (proto : ObjectId) (args : List Value)
    (small : args.length ≤ Arrays.maxLength) :
    Arguments h proto args (listSite h proto args).1 (listSite h proto args).2 :=
  ⟨h.allocate_fresh _,h.node_allocate _,Arrays.build_length _ _ small,
    fun _ i => Arrays.build_slot _ _ (by rw [List.length_map];exact small)
      (Nat.lt_of_lt_of_le i small),
    fun _ _ site => Heap.allocate_preserves site _⟩

def objectResult (v : Value) (h : Heap S) : Option (Outcome S ObjectId) :=
  match v with
  | .object i => some (.normal i,h)
  | _ => some (.typeError,h)

def applyTrap (m : Machine S) (self : Value) (args : List Value) : Trapped S Value :=
  fun h f owner target => do
    guard (args.length ≤ Arrays.maxLength)
    let (id,t) := listSite h m.arrayPrototype args
    m.trap t f (.object owner) [.object target,self,.object id]

def constructTrap (m : Machine S) (args : List Value) (newTarget : ObjectId) :
    Trapped S ObjectId := fun h f owner target => do
  guard (args.length ≤ Arrays.maxLength)
  let (id,t) := listSite h m.arrayPrototype args
  let out ← m.trap t f (.object owner) [.object target,.object id,.object newTarget]
  out.bind objectResult

def call (m : Machine S) (fuel : Nat) : Call S := fun h i self args =>
  through m.links m.getApply (fun t j => m.call t j self args)
    (applyTrap m self args) fuel h i

def construct (m : Machine S) (fuel : Nat) : Build S := fun h i args newTarget =>
  through m.links m.getConstruct (fun t j => m.build t j args newTarget)
    (constructTrap m args newTarget) fuel h i

variable {m : Machine S} {h u t : Heap S} {i owner target f n fuel : Nat}
  {args : List Value} {self : Value}

theorem forward_apply (live : m.links h i = .live target owner)
    (miss : m.getApply h owner = some (.normal none,t)) :
    call m (fuel+1) h i self args = call m fuel t target self args :=
  only_target live miss

theorem forward_construct (live : m.links h i = .live target owner)
    (miss : m.getConstruct h owner = some (.normal none,t)) :
    construct m (fuel+1) h i args n = construct m fuel t target args n :=
  only_target live miss

theorem selected_apply (live : m.links h i = .live target owner)
    (pick : m.getApply h owner = some (.normal (some f),t))
    (small : args.length ≤ Arrays.maxLength) :
    let a := listSite t m.arrayPrototype args
    Arguments t m.arrayPrototype args a.1 a.2 ∧
      call m (fuel+1) h i self args =
        m.trap a.2 f (.object owner) [.object target,self,.object a.1] := by
  refine ⟨arguments _ _ _ small,?_⟩
  rw [call,only_trap live pick,applyTrap]
  simp only [small,guard,↓reduceIte]
  rfl

theorem selected_construct (live : m.links h i = .live target owner)
    (pick : m.getConstruct h owner = some (.normal (some f),t))
    (small : args.length ≤ Arrays.maxLength) :
    let a := listSite t m.arrayPrototype args
    Arguments t m.arrayPrototype args a.1 a.2 ∧
      construct m (fuel+1) h i args n =
        (m.trap a.2 f (.object owner) [.object target,.object a.1,.object n]).bind
          (fun out => out.bind objectResult) := by
  refine ⟨arguments _ _ _ small,?_⟩
  rw [construct,only_trap live pick,constructTrap]
  simp only [small,guard,↓reduceIte]
  rfl

theorem primitive_after_call {p}
    (live : m.links h i = .live target owner)
    (pick : m.getConstruct h owner = some (.normal (some f),t))
    (small : args.length ≤ Arrays.maxLength)
    (ran : let a := listSite t m.arrayPrototype args
           m.trap a.2 f (.object owner) [.object target,.object a.1,.object n] =
             some (.normal (.primitive p),u)) :
    construct m (fuel+1) h i args n = some (.typeError,u) := by
  rw [(selected_construct live pick small).2]
  dsimp only at ran
  rw [ran]
  rfl

end JsProof.Objects.Proxies.Forward

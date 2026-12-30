import Test262SmClassLoopRead

/-!
Install both class descriptors with distinct constructor and prototype links. Reuse the ordinary constructor machine for exits and its uninitialized-this rule for an explicit access. A returned object gets a fresh identity in the retained heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassLoop
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open Classes.Derived (Answer State Why ErrorKind Exit)

open SmIntrinsicError (Kind Checked Ready next)
open TryCatch (World)


open Classes.Derived (intrinsic install functionPrototype objectPrototype ctor proto
  State.withHeap Constructor Definition readThis enter construct)

def initial : State :=
  let (child,env) := install intrinsic (some "foo") functionPrototype none
  {child,env,parent:=none}

theorem installed : initial.self = none ∧ initial.parent = none ∧
    initial.env.h.node initial.child.ctor = some (ctor functionPrototype initial.child.proto) ∧
    initial.env.h.node initial.child.proto = some (proto none initial.child.ctor) :=
  ⟨rfl,rfl,rfl,rfl⟩

-- Return and fall-through execute in the existing constructor machine.
-- The explicit attempt to read this escapes before the following throw.
def code : Body → Constructor
  | .returnsNull => ⟨none,[.perform (.returns (.literal .null))]⟩
  | .returnsUndefined => ⟨none,[.perform (.returns (.literal .undef))]⟩
  | .object => ⟨none,[.perform (.returns (.fresh none))]⟩
  | _ => ⟨none,[]⟩

def definition (b : Body) : Definition := ⟨"foo",false,none,none,some (code b)⟩

def plain : Object := {prototype:=some objectPrototype}

def after (s : State) : Body → State
  | .falls => s.note .enter
  | .object => ((s.note .enter).note .returns).withHeap (s.env.h.allocate plain).2
  | .reads => (s.note .enter).note .readThis
  | _ => (s.note .enter).note .returns

def completion (s : State) : Body → Exit
  | .falls => .normal
  | .returnsNull => .returned (.primitive .null)
  | .returnsUndefined => .returned (.primitive .undef)
  | .object => .returned (.object s.env.h.nodes.length)
  | .reads => .raised .readThis

def answer (s : State) (b : Body) :=
  Classes.Derived.finish (after s b).self (completion s b)

def machine (s : State) (b : Body) : Option (Answer × State) := do
  match b with
  | .reads =>
    let t ← enter (code b) s
    let (.raised reason,u) := readThis t | none
    pure (.exception reason,u)
  | _ => construct (definition b) s "foo"

def Body.allocations : Body → Nat
  | .object => 1
  | _ => 0

structure Ran (s : State) (b : Body) : Prop where
  initialized : s.self = none
  entered : enter (code b) s = some (s.note .enter)
  receiver : (after s b).self = none
  steps : machine s b = some (answer s b,after s b)
  delegated : b ≠ .reads →
    Classes.Derived.Constructed (definition b) s "foo" (answer s b) (after s b)
  beforeThrow : b = .reads → readThis (s.note .enter) = (.raised .readThis,after s b)
  fresh : b = .object → s.env.h.node s.env.h.nodes.length = none ∧
    (after s b).env.h.node s.env.h.nodes.length = some plain
  length : (after s b).env.h.nodes.length =
    s.env.h.nodes.length + b.allocations
  older : ∀ i o, s.env.h.node i = some o → (after s b).env.h.node i = some o

theorem ran {s} (unbound : s.self = none) (b : Body) : Ran s b := by
  refine ⟨unbound,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cases b <;> rfl
  · cases b <;> exact unbound
  · cases b with
    | reads =>
      have err : readThis (s.note .enter) = (.raised .readThis,after s .reads) := by
        change (match s.self with | none => _ | some _ => _) = _
        rw [unbound];rfl
      simp only [machine,code,enter]
      change (match readThis (s.note .enter) with
        | (.raised e,u) => some (Answer.exception e,u) | _ => none) = _
      rw [err];rfl
    | _ => rfl
  · intro no
    apply Classes.Derived.constructed
    cases b <;> first | rfl | exact (no rfl).elim
  · rintro rfl
    change (match s.self with | none => _ | some _ => _) = _
    rw [unbound];rfl
  · rintro rfl
    exact ⟨s.env.h.allocate_fresh plain,s.env.h.node_allocate plain⟩
  · cases b <;> try rfl
    change (s.env.h.nodes ++ [plain]).length = s.env.h.nodes.length+1
    rw [List.length_append];rfl
  · intro i o prev
    cases b <;> first | exact prev | exact Heap.allocate_preserves prev plain

def errorOf : Body → Option SmIntrinsicError.Kind
  | .object => none
  | .returnsNull => some .typeError
  | _ => some .reference

def classify (s : State) : Answer → Option (Option SmIntrinsicError.Kind)
  | .object _ => some none
  | .exception reason =>
    match reason.kind s.env.h with
    | some .typeError => some (some .typeError)
    | some .reference => some (some .reference)
    | _ => none

theorem classified {s b} (ok : Ran s b) : classify (after s b) (answer s b) = some (errorOf b) := by
  unfold answer
  rw [ok.receiver]
  cases b <;> rfl

end JsProof.Test262.SmClassLoop

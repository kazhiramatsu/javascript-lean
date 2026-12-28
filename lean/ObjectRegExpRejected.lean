import ObjectRegExpViolation
import ObjectRegExpConstruct
import ObjectStringMatchAllNull

/-! ECMA-262 (2025) §§22.2.3.2–4 and 22.2.4.1. Error path of
construction with a primitive string and omitted or primitive string
flags. Allocation precedes validation. The fresh RegExp remains
uninitialized and the catch receives a distinct SyntaxError object. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpFault
open Values (Text)
open RegExpConstructor (raw Converted Ops)

structure Input where
  pattern : Text
  flags : Option Text
  deriving Repr, DecidableEq, Lean.ToExpr

def Input.code (x : Input) := x.flags.getD []
def Input.value (x : Input) := Value.primitive (.text x.pattern)
def Input.options (x : Input) := match x.flags with
  | some s => Value.primitive (.text s)
  | none => Value.undef

def Input.failed (x : Input) :=
  (Strings.allowed x.pattern && Strings.allowed x.code) && (diagnose x.pattern x.code).isSome

variable {S : Type} {x : Input}

structure Failure (ops : Ops S) (x : Input) (t : Heap S) : Prop where
  pattern : Converted ops t x.value (.normal x.pattern,t)
  flags : Converted ops t x.options (.normal x.code,t)
  invalid : Rejects x.pattern x.code

theorem converted (x : Input) (h : Heap S) (ops : Ops S) (bad : x.failed = true) :
    Failure ops x h := by
  obtain ⟨small,hit⟩ := Bool.and_eq_true_iff.mp bad
  obtain ⟨p,f⟩ := Bool.and_eq_true_iff.mp small
  constructor
  · exact RegExpConstructor.convert_iff.mp (Strings.MatchCreation.primitive p ops.strings h)
  · obtain ⟨src,flags⟩ := x
    cases flags with
    | none => exact RegExpConstructor.convert_iff.mp rfl
    | some => exact RegExpConstructor.convert_iff.mp (Strings.MatchCreation.primitive f ops.strings h)
  · cases why : diagnose x.pattern x.code with
    | none => rw [why] at hit;cases hit
    | some => exact rejected why

def fault (proto : ObjectId) : Object := {prototype := some proto}

def rejectedCall (ops : Ops S) (proto : ObjectId) (x : Input) (h : Heap S) :
    Option (Outcome S Value) := do
  if x.failed then
    let (_,u) := h.allocate (raw ops.proto)
    let (i,t) := u.allocate (fault proto)
    some (.throwValue (.object i),t)
  else none

def Rejected (ops : Ops S) (proto : ObjectId) (x : Input) (h : Heap S)
    (i : ObjectId) (t : Heap S) :=
  ∃ j u, h.allocate (raw ops.proto) = (j,u) ∧ h.node j = none ∧
    u.node j = some (raw ops.proto) ∧ Failure ops x u ∧
    u.allocate (fault proto) = (i,t) ∧ u.node i = none ∧ t.node i = some (fault proto) ∧
    i ≠ j ∧ t.node j = some (raw ops.proto) ∧
    (∀ k o, h.node k = some o → t.node k = some o) ∧
    ∀ after : Value → Heap S → Option (Outcome S Value),
      Outcome.after (rejectedCall ops proto x h) after = some (.throwValue (.object i),t)

theorem prevents (bad : x.failed = true) (h : Heap S) (ops : Ops S)
    (proto : ObjectId) :
    let (_,u) := h.allocate (raw ops.proto)
    let (i,t) := u.allocate (fault proto)
    Rejected ops proto x h i t := by
  let u := (h.allocate (raw ops.proto)).2
  have placed := Heap.node_allocate h (raw ops.proto)
  have apart : u.nodes.length ≠ h.nodes.length := by
    dsimp only [u,Heap.allocate]
    rw [List.length_append,List.length_singleton]
    exact Nat.succ_ne_self _
  refine ⟨_,u,rfl,h.allocate_fresh (raw ops.proto),placed,converted x u ops bad,rfl,u.allocate_fresh (fault proto),
    u.node_allocate (fault proto),apart,Heap.allocate_preserves placed (fault proto),?_,?_⟩
  · intro k o prior
    exact Heap.allocate_preserves (Heap.allocate_preserves prior (raw ops.proto)) (fault proto)
  · intro after
    rw [rejectedCall,ite_eq_left bad]
    rfl

theorem unrecognized (miss : x.failed = false) (h : Heap S) (ops : Ops S)
    (proto : ObjectId) : rejectedCall ops proto x h = none := by
  rw [rejectedCall,miss];rfl

end JsProof.Objects.RegExpFault

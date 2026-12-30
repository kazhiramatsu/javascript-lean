import Test262SmClassStashClass
import ObjectToDescriptor

/-!
The base allocates a fresh default receiver on each invocation. It returns a separate memoized ordinary object. BindThisValue receives that explicit return even when a previous binding will reject it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassStash
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open Classes.Derived (State Env install intrinsic functionPrototype objectPrototype)

open SmClassEval (Activation Leaf execute rejectThis instanceObj create bound bindNow)
open Classes.Derived (lower)
open SmClassArrow (Code Closure Live Invoked save call read denied early late)

def literal (p : Program) : Object :=
  {prototype:=some objectPrototype,properties:=[(key "prop",.fresh (num p.prop))]}

def prior : Option Nat → V
  | none => .undef
  | some id => .object id

def invoked (s : Activation) : Activation :=
  {SmClassEval.base s with frame := (SmClassEval.base s).frame.note .base}

def parent (p : Program) : Classes.Derived.Parent := {name := some p.parent}

theorem constructed (p : Program) (s : Activation) :
    Classes.Derived.runBase (parent p) (s.frame.note .superCall) =
      some (s.frame.env.h.nodes.length,(invoked s).frame) ∧
    s.frame.env.h.node s.frame.env.h.nodes.length = none ∧
    (invoked s).frame.env.h.node s.frame.env.h.nodes.length = some (instanceObj s) ∧
    (invoked s).frame.self = s.frame.self :=
  ⟨rfl,(SmClassEval.constructed s).2⟩

def created (p : Program) (s : Activation) : Activation :=
  let u := invoked s
  let h := (u.frame.env.h.allocate (literal p)).2
  {u with frame:=(u.frame.withHeap h).note (.writeProp p.prop)}

-- Domain of the captured cell is exactly undefined or a cached ordinary
-- object. The returned id is also the cell's new value on both branches.
def returned (p : Program) (cell : Option Nat) (s : Activation) : Nat × Activation :=
  let u := invoked s
  match cell with
  | none => (u.frame.env.h.nodes.length,created p s)
  | some id => (id,u)

theorem first_result (p : Program) (s : Activation) :
    let (i,t) := returned p none s
    Properties.truthy (prior none) = false ∧
    i = s.frame.env.h.nodes.length+1 ∧ t.frame.env.h.node i = some (literal p) ∧
    t.frame.env.h.node s.frame.env.h.nodes.length = some (instanceObj s) ∧
    t.frame.self = s.frame.self := by
  refine ⟨rfl,?_,(invoked s).frame.env.h.node_allocate (literal p),
    Heap.allocate_preserves (constructed p s).2.2.1 (literal p),rfl⟩
  change (s.frame.env.h.nodes ++ [_]).length = _
  rw [List.length_append];rfl

theorem again_result (p : Program) (s : Activation) (id : Nat)
    (old : s.frame.env.h.node id = some (literal p)) :
    Properties.truthy (prior (some id)) = true ∧
    returned p (some id) s = (id,invoked s) ∧
    (invoked s).frame.env.h.node id = some (literal p) ∧
    (invoked s).frame.env.h.nodes.length = s.frame.env.h.nodes.length + 1 := by
  refine ⟨rfl,rfl,Heap.allocate_preserves old (instanceObj s),?_⟩
  change (s.frame.env.h.nodes ++ [_]).length = _
  rw [List.length_append];rfl

theorem property {p} (ok : eligible p = true) :
    (literal p).own (key "prop") = some (.fresh (num p.prop)) ∧
    (Values.Number.ofNat p.prop).finiteUnits = some (false,p.prop * 2^1074) :=
  ⟨rfl,Values.Number.natural_exact (fields ok).2⟩

def superCall (p : Program) (cell : Option Nat) (s : Activation) : SmClassEval.ResultOf :=
  let (id,t) := returned p cell s
  match t.frame.self with
  | none => (.normal (.object id),{t with frame:={t.frame with self:=some id}})
  | some _ => rejectThis t

theorem first_call {s : Activation} (empty : s.frame.self = none) (p : Program) :
    let (id,t) := returned p none s
    let u := {t with frame:={t.frame with self:=some id}}
    Classes.Derived.bindReceiver none id t.frame = some (.normal,u.frame) ∧
    superCall p none s = (.normal (.object id),u) := by
  have before : (created p s).frame.self = none := empty
  dsimp only [returned]
  constructor
  · rw [Classes.Derived.bindReceiver,before];rfl
    · intro _ h;cases h
  · simp only [superCall,returned,before]

theorem repeated {s : Activation} {id} (old : s.frame.self = some id) (p : Program) :
    Classes.Derived.bindReceiver none id (invoked s).frame = some (.raised .repeated,(invoked s).frame) ∧
    superCall p (some id) s = rejectThis (invoked s) := by
  have set : (invoked s).frame.self = some id := old
  constructor
  · rw [Classes.Derived.bindReceiver,set];rfl
    · intro _ h;cases h
  · simp only [superCall,returned,set]

end JsProof.Test262.SmClassStash

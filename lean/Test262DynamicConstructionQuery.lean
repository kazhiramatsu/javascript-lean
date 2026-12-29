import Test262DynamicConstructionHeap

set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicConstruction
open Objects
open DescriptorScripts (V)
open BoundInvocation (key)
open DynamicFunction (dynamicId globalId)
open FunctionInstance (Store)

inductive Query where
  | returned
  | typeOf
  | member (x : String)
  | globalType (x : String)
  | global (x : String)
  deriving Repr, Lean.ToExpr

structure Claim where
  query : Query
  expected : Option Values.Datum
  deriving Repr, Lean.ToExpr

def Claim.goal (c : Claim) : V :=
  match c.expected with
  | some d => .primitive d
  | none => .object dynamicId

def kind (h : Store) : V → V
  | .object i => .primitive (.text (Assignments.ascii
    (if FunctionInstance.callable h i then "function" else "object")))
  | v => DynamicMetadata.kind v

def read (h : Store) (i : ObjectId) (x : String) : Option V := do
  let (.normal v,_) ← Objects.get inert h i (key x) (.object i) 3 | none
  return v

def Reads (h : Store) (i : ObjectId) (x : String) (v : V) :=
  Get inert h i (key x) (.object i) 3 (.normal v,h)

theorem reads {h i x v} (ok : read h i x = some v) : Reads h i x v := by
  obtain ⟨⟨q,t⟩,got,done⟩ := Assign.bind_some_iff.mp ok
  cases q with
  | normal =>
    cases done
    have proof := get_iff.mpr got
    have stable : ∀ d, Read inert h (.object i) d (.normal v,t) → t = h := by
      intro d access
      cases access <;> rfl
    obtain ⟨slot,step,seen⟩ := proof
    cases stable _ seen
    exact ⟨slot,step,seen⟩
  | _ => cases done

def query (h : Store) (value : V) : Query → Option V
  | .returned => some value
  | .typeOf => some (kind h value)
  | .member x => do
    let .object i := value | none
    read h i x
  | .globalType x => do return kind h (← read h globalId x)
  | .global x => do
    let o ← h.node globalId
    guard (o.own (key x)).isSome
    read h globalId x

def Observed (h : Store) (value : V) (q : Query) (v : V) : Prop :=
  match q with
  | .returned => v = value
  | .typeOf => v = kind h value
  | .member x => ∃ i, value = .object i ∧ Reads h i x v
  | .globalType x => ∃ y, Reads h globalId x y ∧ v = kind h y
  | .global x => ∃ o, h.node globalId = some o ∧
    (o.own (key x)).isSome = true ∧ Reads h globalId x v

theorem observed {h value q v} (ok : query h value q = some v) :
    Observed h value q v := by
  cases q with
  | returned | typeOf => cases ok; rfl
  | member x =>
    cases value with
    | object i => exact ⟨i,rfl,reads ok⟩
    | _ => cases ok
  | globalType x =>
    obtain ⟨y,step,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨y,reads step,rfl⟩
  | global x =>
    obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨own,read⟩ := DescriptorScripts.guard_then.mp rest
    exact ⟨o,node,own,reads read⟩

def accepts (h : Store) (value : V) (c : Claim) : Bool :=
  match query h value c.query with
  | some v => Properties.same v c.goal
  | none => false

theorem accepted {h value c} (ok : accepts h value c = true) :
    Observed h value c.query c.goal := by
  unfold accepts at ok
  split at ok
  · next v eq =>
    cases (Properties.same_iff _ _).mp ok
    exact observed eq
  · cases ok

end JsProof.Test262.DynamicConstruction

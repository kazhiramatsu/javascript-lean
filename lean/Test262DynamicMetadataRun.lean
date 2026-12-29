import Test262DynamicMetadataName

set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicMetadata
open Objects
open DescriptorScripts (V Modes)
open FunctionGate (functionId methodId)
open FunctionInstance (invoke callable)
open DynamicFunction (Form dynamicId base)
open BoundInvocation (key)

inductive Select where
  | current | constructorRef | text | callKind | lengthKind | length
  deriving Repr, Lean.ToExpr

def kind : V → V
  | .object i => .primitive (.text (Assignments.ascii
      (if callable initial i then "function" else "object")))
  | .symbol _ => .primitive (.text (Assignments.ascii "symbol"))
  | .primitive d => .primitive (.text (Assignments.ascii
    (match d with
    | .undef => "undefined" | .null => "object" | .number _ => "number"
    | .text _ => "string" | .flag _ => "boolean" | .big _ => "bigint")))

def arity : V := .primitive (.number (.ofNat 1))

def value : Select → V
  | .current => .object dynamicId
  | .constructorRef => .object functionId
  | .text => .primitive (.text label)
  | .callKind => kind (.object (methodId .call))
  | .lengthKind => kind arity
  | .length => arity

def Observes : Select → V → Prop
  | .current, v => v = .object dynamicId
  | .constructorRef, v => Read dynamicId (key "constructor") v
  | .text, v => Tagging.Describes brand initial (.object dynamicId) (.normal v,initial)
  | .callKind, v => ∃ m, Read dynamicId (key "call") m ∧ v = kind m
  | .lengthKind, v => ∃ m n, Read dynamicId (key "call") (.object m) ∧
      Read m Assign.lengthKey n ∧ v = kind n
  | .length, v => ∃ m, Read dynamicId (key "call") (.object m) ∧ Read m Assign.lengthKey v

theorem observes (s : Select) : Observes s (value s) := by
  cases s with
  | current => rfl
  | constructorRef => exact constructor_read
  | text => exact function_label
  | callKind => exact ⟨_,method_read.1,rfl⟩
  | lengthKind => exact ⟨_,_,method_read.1,method_length,rfl⟩
  | length => exact ⟨_,method_read.1,method_length⟩

structure Claim where
  what : Select
  equal : Bool
  expected : Option Values.Datum
  deriving Repr, Lean.ToExpr

def Claim.goal (c : Claim) : V :=
  match c.expected with
  | none => .object functionId
  | some d => .primitive d

def Claim.ok (c : Claim) := Properties.same (value c.what) c.goal == c.equal

def Satisfied (c : Claim) : Prop :=
  ∃ v, Observes c.what v ∧ (v = c.goal ↔ c.equal = true)

theorem checked {cs : List Claim} (ok : cs.all Claim.ok = true) :
    ∀ c ∈ cs, Satisfied c := by
  induction cs with
  | nil => intro c m; cases m
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    intro c m
    cases m with
    | head =>
      have yes : Properties.same (value x.what) x.goal = x.equal := eq_of_beq first
      exact ⟨_,observes x.what,((Properties.same_iff _ _).symm.trans (by rw [yes]))⟩
    | tail _ member => exact ih rest c member

inductive Program where
  | sequence (mode : Form) (claims : List Claim)
  | probes (expected : Values.Text)
  deriving Repr, Lean.ToExpr

def check (_ : Modes) (helper : Bool) : Program → Bool
  | .sequence _ claims => !helper && claims.all Claim.ok
  | .probes expected => helper && Properties.same anonymous (.primitive (.text expected))

def Verified (helper : Bool) : Program → Prop
  | .sequence mode claims => helper = false ∧ Made mode ∧ ∀ c ∈ claims, Satisfied c
  | .probes expected =>
    helper = true ∧ Made .call ∧ alloc base = (dynamicId,initial) ∧
    Get invoke initial dynamicId field (.object dynamicId) 1
      (.normal (.primitive (.text expected)),initial) ∧
    ¬ Properties.Enumerates second.2 second.1 field ∧
    Properties.WriteProbe invoke third.2 third.1 field anonymous attempt false third.2 ∧
    Properties.delete fourth.2 fourth.1 field = some (.normal true,erased third.2) ∧
    dynamicId < second.1 ∧ second.1 < third.1 ∧ third.1 < fourth.1

theorem verified {m : Modes} {helper : Bool} {p : Program}
    (accepted : check m helper p = true) : Verified helper p := by
  cases p with
  | sequence mode claims =>
    obtain ⟨k,ok⟩ := Bool.and_eq_true_iff.mp accepted
    rw [Bool.not_eq_true'] at k
    exact ⟨k,made mode,checked ok⟩
  | probes expected =>
    obtain ⟨k,ok⟩ := Bool.and_eq_true_iff.mp accepted
    refine ⟨k,made .call,first,?_,hidden initial,readonly_name second.2,
      (configurable third.2).1,separate⟩
    have same := (Properties.same_iff _ _).mp ok
    rw [← same]
    exact value_read base

end JsProof.Test262.DynamicMetadata

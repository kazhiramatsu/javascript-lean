import Test262DescriptorBagCollect

/-! Assertions observe the committed target and the getter's flag.
The target is a fresh ordinary object. All admitted reads are free
of calls, including a setter-only descriptor whose Get is undefined. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorBag
open Objects
open Values (Datum Text)

inductive Query where
  | flag
  | own (k : Key)
  | read (k : Key) (typeName : Bool)
  deriving Lean.ToExpr, Repr

structure Claim where
  query : Query
  expected : Datum
  deriving Lean.ToExpr, Repr

structure Program where
  plan : Plan
  claims : List Claim
  deriving Lean.ToExpr, Repr

def project (typeName : Bool) (d : Datum) : Datum :=
  if typeName then .text (Assignments.ascii
    (DescriptorScripts.typeofValue DescriptorScripts.fresh (.primitive d))) else d

def primitive : Option Descriptor → Option Datum
  | none | some (.accessor none ..) => some .undef
  | some (.data (.primitive d) ..) => some d
  | _ => none

def query (h : Store) : Query → Option Datum
  | .flag => some (.flag h.extra.result)
  | .own k => do
    let o ← h.node target
    return .flag (o.own k).isSome
  | .read k asType => do
    let hit ← search h target k h.nodes.length
    let d ← primitive (hit.map Found.descriptor)
    return project asType d

inductive Answer (h : Store) : Query → Datum → Prop where
  | flag : Answer h .flag (.flag h.extra.result)
  | own : h.node target = some o → Answer h (.own k) (.flag (o.own k).isSome)
  | read : Get invoke h target k (.object target) h.nodes.length (.normal (.primitive d),h) →
      Answer h (.read k asType) (project asType d)

theorem primitive_read (h : Store) {d desc} (ok : primitive desc = some d) :
    Read invoke h (.object target) desc (.normal (.primitive d),h) := by
  cases desc with
  | none => cases ok; exact .absent
  | some desc =>
    cases desc with
    | data v w e c => cases v <;> cases ok; exact .data
    | accessor g s e c => cases g <;> cases ok; exact .missing

theorem query_answer {h q d} (ok : query h q = some d) : Answer h q d := by
  cases q with
  | flag => cases ok;exact .flag
  | own k =>
    rw [query] at ok
    obtain ⟨_,node,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq
    exact .own node
  | read k mode =>
    rw [query] at ok
    obtain ⟨_,found,next⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,converted,eq⟩ := Assign.bind_some_iff.mp next
    cases eq
    exact .read ⟨_,search_iff.mpr found,primitive_read h converted⟩

def agrees (h : Store) (c : Claim) : Bool :=
  match query h c.query with
  | some d => Harness.same d c.expected
  | none => false

def check (p : Program) :=
  match transfer p.plan with
  | none => false
  | some t => p.claims.all (agrees t)

def Verified (p : Program) : Prop :=
  ∃ t, Transferred p.plan t ∧ ∀ c ∈ p.claims, Answer t c.query c.expected

theorem agrees_all (h : Store) (claims : List Claim)
    (ok : claims.all (agrees h) = true) : ∀ c ∈ claims, Answer h c.query c.expected := by
  induction claims with
  | nil => intro c mem;cases mem
  | cons c rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    intro claim mem
    cases mem with
    | tail _ hit => exact ih ok.2 _ hit
    | head =>
      have holds := ok.1
      rw [agrees] at holds
      cases val : query h c.query with
      | none => rw [val] at holds;cases holds
      | some d =>
        rw [val] at holds
        rw [← Harness.same_iff d c.expected |>.mp holds]
        exact query_answer val

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  rw [check] at ok
  cases ran : transfer p.plan with
  | none => rw [ran] at ok;cases ok
  | some t =>
    rw [ran] at ok
    exact ⟨t,transfer_iff.mp ran,agrees_all _ _ ok⟩

end JsProof.Test262.DescriptorBag

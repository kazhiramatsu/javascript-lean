import Test262SpeciesCaptureCall

/-! Read only the observable slots of the captured arguments object.
Before accepting a numeric length, require the original data descriptor
at index zero to contain exactly the canonical Number for the recovered
integer. This extra equality rules out a stored negative zero. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SpeciesCaptures
open Objects
open DescriptorScripts (guard_then)

def decode (o : Object) : Option Nat :=
  match o.own (Assign.indexKey 0) with
  | some (.data (.primitive (.number x)) ..) => Arrays.asLength x
  | _ => none

def inspect (h : Realm) (name : String) : Option Nat := do
  let id ← SpeciesScripts.objectNamed h name
  let o ← h.node id
  let n ← decode o
  guard (decide (o.own Assign.lengthKey = some (Arguments.size 1) ∧
    o.own (Assign.indexKey 0) = some (.fresh (SpeciesScripts.index n))))
  return n

def Present (h : Realm) (name : String) (n : Nat) : Prop :=
  ∃ id o, SpeciesScripts.objectNamed h name = some id ∧ h.node id = some o ∧
    Captures o n ∧ n ≤ Arrays.maxLength

variable {h : Realm} {name : String} {o : Object} {n : Nat} {p : Program}

theorem decode_iff (cap : Captures o n) : decode o = some n ↔ n ≤ Arrays.maxLength := by
  rw [decode,cap.2]
  change Arrays.asLength (.ofNat n) = some n ↔ _
  exact ⟨fun ok => ((Arrays.asLength_iff _ _).mp ok).1,Arrays.asLength_natural⟩

theorem inspect_iff : inspect h name = some n ↔ Present h name n := by
  constructor
  · intro ok
    obtain ⟨id,seen,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨obj,node,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨size,read,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨checked,eq⟩ := guard_then.mp rest
    cases eq
    have slots : Captures obj n := by
      unfold Captures
      exact of_decide_eq_true checked
    exact ⟨_,_,seen,node,slots,(decode_iff slots).mp read⟩
  · rintro ⟨id,obj,seen,node,cap,small⟩
    refine Assign.bind_some_iff.mpr ⟨_,seen,Assign.bind_some_iff.mpr ⟨_,node,?_⟩⟩
    refine Assign.bind_some_iff.mpr ⟨_,(decode_iff cap).mpr small,?_⟩
    refine guard_then.mpr ⟨?_,rfl⟩
    apply decide_eq_true
    exact cap

theorem Present.unique {other : Nat} (one : Present h name n) (two : Present h name other) :
    n = other := Option.some.inj ((inspect_iff.mpr one).symm.trans (inspect_iff.mpr two))

def before (p : Program) (h : Realm) : Option Bool :=
  match p.code.globals,p.claims.extra with
  | none,none => some true
  | some g,some claims => do
    guard (← SpeciesScripts.Observation.check h (.same g.count claims.count))
    SpeciesScripts.Observation.check h (.proto g.receiver claims.prototype)
  | _,_ => none

def Before (p : Program) (h : Realm) : Prop :=
  match p.code.globals,p.claims.extra with
  | none,none => True
  | some g,some claims =>
    SpeciesScripts.Observed h (.same g.count claims.count) ∧
    SpeciesScripts.Observed h (.proto g.receiver claims.prototype)
  | _,_ => False

theorem before_iff : before p h = some true ↔ Before p h := by
  unfold before Before
  cases p.code.globals <;> cases p.claims.extra
  · exact ⟨fun _ => trivial,fun _ => rfl⟩
  · exact ⟨(fun eq => by cases eq),False.elim⟩
  · exact ⟨(fun eq => by cases eq),False.elim⟩
  · constructor
    · intro ok
      obtain ⟨b,count,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨rfl,proto⟩ := guard_then.mp rest
      exact ⟨count,proto⟩
    · rintro ⟨count,proto⟩
      exact Assign.bind_some_iff.mpr ⟨true,count,guard_then.mpr ⟨rfl,proto⟩⟩

def identity (p : Program) (h : Realm) : Option Bool :=
  match p.code.globals,p.claims.extra with
  | none,none => some true
  | some g,some claims => do
    let actual ← SpeciesScripts.objectNamed h g.result
    let expected ← SpeciesScripts.objectNamed h claims.expected
    return actual == expected
  | _,_ => none

def Identity (p : Program) (h : Realm) : Prop :=
  match p.code.globals,p.claims.extra with
  | none,none => True
  | some g,some claims =>
    ∃ id, SpeciesScripts.objectNamed h g.result = some id ∧
      SpeciesScripts.objectNamed h claims.expected = some id
  | _,_ => False

theorem identity_iff : identity p h = some true ↔ Identity p h := by
  unfold identity Identity
  cases p.code.globals <;> cases p.claims.extra
  · exact ⟨fun _ => trivial,fun _ => rfl⟩
  · exact ⟨(fun eq => by cases eq),False.elim⟩
  · exact ⟨(fun eq => by cases eq),False.elim⟩
  · constructor
    · intro ok
      obtain ⟨id,actual,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨other,expected,eq⟩ := Assign.bind_some_iff.mp rest
      have same : id = other := Nat.eq_of_beq_eq_true (Option.some.inj eq)
      exact ⟨id,actual,expected.trans (congrArg some same.symm)⟩
    · rintro ⟨id,actual,expected⟩
      exact Assign.bind_some_iff.mpr ⟨_,actual,
        Assign.bind_some_iff.mpr ⟨_,expected,congrArg some (Nat.beq_refl _)⟩⟩

def Same (v : V) (expected : Scalar) : Prop :=
  ∃ d, expected.eval = some d ∧ v = .primitive d

theorem compare_iff {v : V} {s : Scalar} :
    SpeciesScripts.compare v s = true ↔ Same v s := by
  rw [SpeciesScripts.compare,Same]
  cases s.eval with
  | none => exact ⟨(fun eq => by cases eq),by rintro ⟨_,eq,_⟩;cases eq⟩
  | some x =>
    constructor
    · intro ok
      exact ⟨_,rfl,(Properties.same_iff _ _).mp ok⟩
    · rintro ⟨_,eq,same⟩
      cases eq
      exact (Properties.same_iff _ _).mpr same

def observe (p : Program) (h : Realm) : Option Nat := do
  guard (← before p h)
  let n ← inspect h p.code.args
  guard (SpeciesScripts.compare (SpeciesScripts.index 1) p.claims.length)
  guard (SpeciesScripts.compare (SpeciesScripts.index n) p.claims.first)
  guard (← identity p h)
  return n

structure Observed (p : Program) (h : Realm) (n : Nat) : Prop where
  earlier : Before p h
  arguments : Present h p.code.args n
  arity : Same (SpeciesScripts.index 1) p.claims.length
  size : Same (SpeciesScripts.index n) p.claims.first
  result : Identity p h

theorem observe_iff : observe p h = some n ↔ Observed p h n := by
  constructor
  · intro ok
    obtain ⟨b,earlier,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨yes,rest⟩ := guard_then.mp rest
    rw [yes] at earlier
    obtain ⟨m,seen,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨arity,rest⟩ := guard_then.mp rest
    obtain ⟨size,rest⟩ := guard_then.mp rest
    obtain ⟨flag,result,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨good,eq⟩ := guard_then.mp rest
    rw [good] at result
    cases eq
    exact ⟨before_iff.mp earlier,inspect_iff.mp seen,compare_iff.mp arity,compare_iff.mp size,
      identity_iff.mp result⟩
  · intro ok
    refine Assign.bind_some_iff.mpr ⟨_,before_iff.mpr ok.earlier,guard_then.mpr ⟨rfl,?_⟩⟩
    refine Assign.bind_some_iff.mpr ⟨_,inspect_iff.mpr ok.arguments,?_⟩
    refine guard_then.mpr ⟨compare_iff.mpr ok.arity,guard_then.mpr ⟨compare_iff.mpr ok.size,?_⟩⟩
    exact Assign.bind_some_iff.mpr ⟨_,identity_iff.mpr ok.result,rfl⟩

end JsProof.Test262.SpeciesCaptures

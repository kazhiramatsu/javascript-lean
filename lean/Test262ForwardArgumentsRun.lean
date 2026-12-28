import Test262ForwardArgumentsCall

/-! Check observations only after normal return and publication of a
constructor result. Every inequality in the supported test-throw guard
must evaluate to false. Those guards use strict equality. Test262
assert.sameValue uses SameValue. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ForwardArguments
open Objects
open DescriptorScripts (V Store)

def after (h : Store) (v : V) : Follow → Option V
  | .direct => some v
  | .length => do
    let .object i := v | none
    BoundInvocation.read h i Assign.lengthKey
  | .index n => do
    let .object i := v | none
    BoundInvocation.read h i (Assign.indexKey n)
  | .constructorRef => do
    let .object i := v | none
    guard ((← h.node i).prototype == some arrayProto)
    BoundInvocation.read h i ctorKey

def observe (h : Store) (q : Query) : Option V := do
  let (v,t) ← ForwardReceiver.observe h q.base (some q.property)
  let y ← after t v q.follow
  if !q.typeof then return y
  let kind := if y == .object arrayCtor then "function" else DescriptorScripts.typeofValue t y
  return .primitive (.text (Assignments.ascii kind))

def expected : Expected → V
  | .scalar x => .primitive x
  | .arrayCtor => .object arrayCtor

def holds (h : Store) (q : Query) :=
  match observe h q with
  | none => false
  | some v =>
    let rhs := expected q.expected
    if q.guardIf then DescriptorScripts.strictEq v rhs else Test262.Properties.same v rhs

def Answered (h : Store) (q : Query) :=
  ∃ v, observe h q = some v ∧
    (if q.guardIf then DescriptorScripts.strictEq v (expected q.expected) = true
      else v = expected q.expected)

theorem answered {h q} : holds h q = true ↔ Answered h q := by
  unfold holds Answered
  cases read : observe h q with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨v,bad,_⟩; cases bad
  | some v =>
    constructor
    · intro ok
      refine ⟨v,rfl,?_⟩
      cases g : q.guardIf with
      | false => rw [g] at ok; exact (Test262.Properties.same_iff _ _).mp ok
      | true => rw [g] at ok; exact ok
    · rintro ⟨_,eq,ok⟩
      cases eq
      cases g : q.guardIf with
      | false => rw [g] at ok; exact (Test262.Properties.same_iff _ _).mpr ok
      | true => rw [g] at ok; exact ok

def runSite (f : Frame) (b : Target) (site : Site) : Option Store := do
  let self ← receiver f site.receiver
  let (operands,h) ← supplies f f.heap site.operands
  let q ← request site.apply operands
  let (.normal .undef,t) ← send b h self q | none
  return exit f t

def Ran (f : Frame) (b : Target) (site : Site) (out : Store) :=
  ∃ self operands h q actual t, receiver f site.receiver = some self ∧
    Evaluated f f.heap site.operands operands h ∧ request site.apply operands = some q ∧
    Transfer q h actual ∧ Dispatched b h self actual t ∧ out = exit f t

theorem executed {f b site out} (ok : runSite f b site = some out) : Ran f b site out := by
  obtain ⟨self,r,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨ops,h⟩,args,more⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨q,method,last⟩ := Assign.bind_some_iff.mp more
  obtain ⟨⟨result,t⟩,call,eq⟩ := Assign.bind_some_iff.mp last
  cases result with
  | normal v =>
    cases v with
    | primitive d =>
      cases d with
      | undef =>
        cases eq
        obtain ⟨vs,transferred,finished⟩ := sent call
        exact ⟨self,ops,h,q,vs,t,r,supplied_iff.mp args,method,transferred,finished,rfl⟩
      | _ => cases eq
    | _ => cases eq
  | _ => cases eq

def initial (strict : Bool) (p : Program) := enter strict (objectBinding p.top) p.outer

def checkAt (strict : Bool) (b : Target) (p : Program) :=
  match runSite (initial strict p) b p.site with
  | none => false
  | some out => p.checks.all (holds out)

def Completed (strict : Bool) (b : Target) (p : Program) :=
  ∃ out, Ran (initial strict p) b p.site out ∧ ∀ q ∈ p.checks, Answered out q

theorem completed {strict b p} (ok : checkAt strict b p = true) : Completed strict b p := by
  unfold checkAt at ok
  cases step : runSite (initial strict p) b p.site with
  | none => rw [step] at ok; cases ok
  | some t =>
    rw [step] at ok
    exact ⟨t,executed step,fun q mem => answered.mp ((Values.checked_all _ _).mp ok q mem)⟩

def check (p : Program) : Bool :=
  match compile p.producer p.site.source with
  | none => false
  | some b => !p.checks.isEmpty && validNames p b && checkAt false b p && checkAt true b p

def Verified (p : Program) :=
  p.checks.isEmpty = false ∧ ∃ b, Created p.producer p.site.source b ∧
    validNames p b = true ∧ ∀ strict, Completed strict b p

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases got : compile p.producer p.site.source with
  | none => rw [got] at ok; cases ok
  | some b =>
    rw [got] at ok
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨seen,good⟩,sloppy⟩,strict⟩ := ok
    refine ⟨seen,b,compiled got,good,?_⟩
    intro mode
    cases mode
    · exact completed sloppy
    · exact completed strict

end JsProof.Test262.ForwardArguments

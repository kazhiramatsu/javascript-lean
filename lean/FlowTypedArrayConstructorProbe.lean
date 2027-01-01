import FlowTypedArrayConstructorNew

/-! The harness first probes the candidate as newTarget, then checks
the observed answer against the literal. The method used by new is
fetched again from its own base. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayConstructorComposition
open TypedArrayConstructors
open TypedArrayBrands (Entry Store)
open ConstructorCheck (Code system Trace trace_iff expect expect_iff)
open Flow (Runs)
variable {p : TypedArrayConstructors.Program} {e : Entry} {n m : Nat}
  {member : TypedArrayConstructors.Member} {seed : Option Seed}
open Flow.Linear (machine require require_iff isolate)
open TypedArrayBrandComposition (typed typed_eq)
open Objects (Calls Heap)
variable {call : Calls Unit} {h t : Store}
open ConstructorCheck (gate gate_iff)
variable {out : ConstructorCheck.Result}

def probe (p : TypedArrayConstructors.Program) : Code Entry :=
  (ConstructorCheck.require (p.tested.find none) "unknown method").bind fun ref =>
    (ConstructorCheck.helper (.method ref.method)).bind fun answer =>
      (expect (decide (answer = p.expected))).bind fun _ =>
        (ConstructorCheck.assertion .sameValue answer).bind fun _ => .done ref

structure Probed (p : TypedArrayConstructors.Program) (e : Entry) : Prop where
  found : p.tested.find none = some e
  observed : Constructors.HelperReturns (.method e.method) p.expected
  asserted : Constructors.Probe.asserted .sameValue p.expected

theorem probe_iff : Runs system (probe p) n e m ↔ Probed p e ∧ n = m := by
  rw [probe,Runs.bind_iff]
  constructor
  · rintro ⟨ref,_,read,last⟩
    obtain ⟨found,rfl⟩ := ConstructorCheck.require_iff.mp read
    obtain ⟨answer,_,tested,more⟩ := Runs.bind_iff.mp last
    obtain ⟨observed,rfl⟩ := ConstructorCheck.helper_iff.mp tested
    obtain ⟨⟨⟩,_,checked,done⟩ := Runs.bind_iff.mp more
    obtain ⟨matched,rfl⟩ := expect_iff.mp checked
    have eq : answer = p.expected := of_decide_eq_true matched
    subst answer
    obtain ⟨⟨⟩,_,verified,returned⟩ := Runs.bind_iff.mp done
    obtain ⟨asserted,rfl⟩ := ConstructorCheck.assertion_iff.mp verified
    cases returned
    exact ⟨⟨found,observed,asserted⟩,rfl⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨e,n,ConstructorCheck.require_iff.mpr ⟨ok.found,rfl⟩,
      Runs.bind_iff.mpr ⟨p.expected,n,ConstructorCheck.helper_iff.mpr ⟨ok.observed,rfl⟩,
        Runs.bind_iff.mpr ⟨(),n,expect_iff.mpr ⟨decide_eq_true rfl,rfl⟩,
          Runs.bind_iff.mpr ⟨(),n,ConstructorCheck.assertion_iff.mpr ⟨ok.asserted,rfl⟩,.done⟩⟩⟩⟩

def launch (call : Calls Unit) (p : TypedArrayConstructors.Program) :=
  (Flow.LinearPrefix.right.lift id (probe p)).bind fun checked =>
    (construct call p).bind fun actual =>
      if checked = actual.1.1 then .done actual else .blocked "different method identities"

theorem launch_iff :
    Runs vm (launch call p) ({},n) ((e,h),out) (t,m) ↔
    Probed p e ∧ EvaluateNew p e n out m ∧ h = p.initial ∧ t = p.initial := by
  rw [launch,Runs.bind_iff]
  constructor
  · rintro ⟨tested,⟨state,cursor⟩,test,next⟩
    obtain ⟨probe,head⟩ := (Flow.LinearPrefix.second ConstructorCheck.expansion).runs_iff.mp test
    change (({} : Store),cursor) = (state,cursor) at head
    cases head
    obtain ⟨read,same⟩ := probe_iff.mp probe
    change n = cursor at same
    subst cursor
    obtain ⟨⟨⟨found,st⟩,result⟩,_,new,checked⟩ := Runs.bind_iff.mp next
    by_cases equal : tested = found
    · rw [ite_eq_left equal] at checked
      cases checked
      exact ⟨equal ▸ read,construct_iff.mp new⟩
    · rw [ite_eq_right equal] at checked; cases checked
  · rintro ⟨read,new⟩
    refine ⟨e,({},n),(Flow.LinearPrefix.second ConstructorCheck.expansion).runs_iff.mpr
      ⟨probe_iff.mpr ⟨read,rfl⟩,rfl⟩,Runs.bind_iff.mpr ⟨_,_,construct_iff.mpr new,?_⟩⟩
    rw [ite_eq_left (Eq.refl e)]
    exact .done

end JsProof.Test262.TypedArrayConstructorComposition

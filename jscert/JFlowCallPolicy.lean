import JFlowObligations
import FlowPolicyDecision

/-!
Read an obligation from the compiled file by declaration index. With
the entry permission established, the remaining condition is equivalent
to authorization of every call on the policy-free execution. This works
even for arbitrary, noncomputable contract preconditions.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.CallPolicy
open JsProof.Flow JsProof.Flow.Conditions
open Frames Integers CallArguments Assembly Obligations
variable {m ds : Module} {cs : Contracts} {fn : Flow.Decl} {i n : Nat}
  {c : Flow.Contract} {s : World} {r : Val} {input : InputsByName}
  {args extra : List Val} {need : Prop}

theorem locate {items : Collection m ds} {h : Heap}
    (hit : Module.entryAt (rows cs h input items) i = some (args,need)) :
    ∃ (d : Flow.Decl) (p : Procedure m d), Module.entryAt ds i = some d ∧
      args = Arguments.pack d.params input ∧ (need ↔ p.code.needs cs h input) := by
  induction items generalizing i with
  | nil => cases hit
  | cons p _ ih =>
    cases i with
    | zero => cases hit; exact ⟨_,p,rfl,rfl,Iff.rfl⟩
    | succ j => exact ih (i := j) hit

theorem entered (p : Procedure m fn)
    (found : Module.functionAt m i = some fn)
    (access : permit m cs (.invoke i r (Arguments.pack fn.params input ++ extra)) s)
    (legal : p.code.needs cs s.heap input) :
    Runs (guarded m cs) (entryCall i r (Arguments.pack fn.params input ++ extra)) s
      (Exponent.result (p.code.compute input)) s := by
  obtain ⟨last,inside,eq⟩ := p.enter s.heap r input extra legal
  have run := Application.invoke found access inside
  rw [eq] at run
  exact run

theorem entered_iff (p : Procedure m fn)
    (found : Module.functionAt m i = some fn)
    (access : permit m cs (.invoke i r (Arguments.pack fn.params input ++ extra)) s) :
    p.code.needs cs s.heap input ↔ ∃ out t, Runs (guarded m cs)
      (entryCall i r (Arguments.pack fn.params input ++ extra)) s out t := by
  refine ⟨fun legal => ⟨_,_,entered p found access legal⟩,?_⟩
  rintro ⟨_,_,run⟩
  obtain ⟨_,_,inside⟩ := Application.invoked_prefix found run
  exact p.required inside

theorem unrestricted (items : Collection m m)
    (hit : Module.entryAt (rows cs s.heap input items) i = some (args,need))
    (r : Val) (extra : List Val) :
    ∃ out, Runs (system m) (entryCall (i+1) r (args ++ extra)) s out s := by
  obtain ⟨d,p,found,rfl,_⟩ := locate hit
  have gate := permitted items
  obtain ⟨other,listed⟩ := destination items found
  have allow := (permit_iff (m := m) (id := i+1) (fn := d) (c := Assembly.contract other)
    (cs := specs items) (s := s) (r := r) (args := Arguments.pack d.params input ++ extra)
    found listed rfl).mpr ⟨input,extra,rfl⟩
  exact ⟨_,(entered p (i := i+1) found allow (p.code.covered gate s.heap input)).erase⟩

theorem checked_iff {items : Collection m m}
    (hit : Module.entryAt (rows cs s.heap input items) i = some (args,need))
    (access : permit m cs (.invoke (i+1) r (args ++ extra)) s) :
    need ↔ ∃ out t, Runs (guarded m cs) (entryCall (i+1) r (args ++ extra)) s out t := by
  obtain ⟨d,p,found,rfl,equiv⟩ := locate hit
  exact equiv.trans (entered_iff p found access)

theorem visited_iff {items : Collection m m}
    (hit : Module.entryAt (rows cs s.heap input items) i = some (args,need))
    (access : permit m cs (.invoke (i+1) r (args ++ extra)) s) :
    need ↔ ∀ q u, Visits (Flow.expand m) (entryCall (i+1) r (args ++ extra)) s q u →
      permit m cs q u := by
  rw [checked_iff hit access]
  refine ⟨fun ⟨_,_,ran⟩ => ran.authorized,fun all => ?_⟩
  obtain ⟨_,ran⟩ := unrestricted _ hit r extra
  exact ⟨_,_,Runs.policy_iff.mpr ⟨ran,all⟩⟩

end JsProof.JSCert.FlowBridge.CallPolicy

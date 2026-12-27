import Test262AsyncGenEnterRead

/-!
Verified allocation order and realm-specific fallback for complete
Scripts. The acts of calling and inspecting an async generator create
no promise jobs in this fragment. No iterator request is made.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncGenEnter
open Objects
open GeneratorMeta (V Store)

def check (profile : Profile) (p : Program) : Bool :=
  decide (p.profile = profile) && p.evaluate.isSome

theorem check_iff {profile p} : check profile p = true ↔
    p.profile = profile ∧ ∃ xs t, History p xs t := by
  rw [check,Bool.and_eq_true,decide_eq_true_iff]
  constructor
  · intro h
    cases e : p.evaluate with
    | none => rw [e] at h; cases h.2
    | some y => exact ⟨h.1,y.1,y.2,evaluate_iff.mp e⟩
  · rintro ⟨tag,xs,t,h⟩
    rw [evaluate_iff.mpr h]
    exact ⟨tag,rfl⟩

/-- A timing assertion sees an actual write before allocation. If
the caller supplies a non-undefined argument instead, the initializer
is skipped and the function still points to the original object. -/
theorem before_create (g : Factory) :
    ∃ t o, invoke g g.create timingSource = some (o,t) ∧
      o.log = [.instantiate,.put (.primitive .null),.initialize (.primitive .null),
        .get (.primitive .null),.create o.id g.defaultProto,.begin] ∧
      o.parameter = some (.primitive .null) ∧
      o.parent = g.defaultProto ∧ o.parent ≠ originals ∧
      saved t = some (.primitive .null) ∧
      t.node originals = some g.ownObject ∧
      t.node o.id = some (instanceObject g.defaultProto) := by
  obtain ⟨live,snapshot,_,_,diff⟩ := fresh g
  obtain ⟨t,h,slot,frame⟩ := invoke_exact live g timingSource
  exact ⟨t,_,h,rfl,rfl,rfl,diff,slot.read,
    frame.preserve originals (by decide) _ snapshot,frame.installed⟩

theorem when_supplied (g : Factory) (rhs actual : V) (supplied : actual ≠ .undef) :
    ∃ t o, invoke g g.create (.initializer rhs actual) = some (o,t) ∧
      o.log = [.instantiate,.initialize actual,.get (.object originals),
        .create o.id originals,.begin] ∧
      o.parent = originals ∧ o.parameter = some actual ∧ saved t = some (.object originals) := by
  obtain ⟨t,h,slot,_⟩ := invoke_exact (fresh g).1 g (.initializer rhs actual)
  rw [Source.value,ite_eq_right supplied] at slot h
  refine ⟨t,_,h,?_,rfl,?_,slot.read⟩
  · rw [expected,Source.events,ite_eq_right supplied]
    rfl
  · rw [expected,Source.bound,ite_eq_right supplied]

theorem other_realm {v rest xs t} (h : History (.fallback true v rest) xs t)
    {x} (hit : x ∈ xs) :
    x.parent = intrinsic .asyn 1 ∧ x.parent ≠ intrinsic .asyn 0 ∧
    x.parent ≠ intrinsic .sync 1 := by
  have eq : x.parent = intrinsic .asyn 1 :=
    h.fallback (Program.reset (.fallback true v rest)) hit
  rw [eq]
  exact ⟨rfl,by decide,by decide⟩

def Pass (profile : Profile) (strict : Bool) (source : String) : Prop :=
  ∃ ts p xs t, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
    p.profile = profile ∧ History p xs t

theorem pass {src header body : String} {ts : Tokens} {p : Program} {profile}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : check profile p = true) (strict : Bool) : Pass profile strict (script strict src) := by
  obtain ⟨tag,xs,t,h⟩ := check_iff.mp ok
  exact ⟨ts,p,xs,t,lexedWith lexAll bind comment tokens strict,read,tag,h⟩

theorem Pass.replay {profile strict source} (h : Pass profile strict source) :
    ∃ ts p, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
      check profile p = true := by
  obtain ⟨ts,p,xs,t,lex,read,mode,history⟩ := h
  exact ⟨ts,p,lex,read,check_iff.mpr ⟨mode,xs,t,history⟩⟩

theorem Pass.observed {profile strict source} (h : Pass profile strict source) :
    ∃ ts p xs t, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
      p.profile = profile ∧ p.evaluate = some (xs,t) ∧ History p xs t ∧
      xs.length = p.count ∧ p.count > 0 ∧ (xs.map Observation.id).Nodup ∧
      t.node originals = some p.fn.ownObject ∧
      ∀ x ∈ xs, x.parent = p.fn.defaultProto ∧ t.node x.id = some (instanceObject x.parent) ∧
        x.suspension = initial p.fn.family ∧ p.agrees p.reference x = true := by
  obtain ⟨ts,p,xs,t,lex,read,mode,run⟩ := h
  refine ⟨ts,p,xs,t,lex,read,mode,evaluate_iff.mpr run,run,
    run.length.1.trans p.calls_count,p.nonempty,run.unique,
    run.frame (by decide) (fresh p.fn).2.1,?_⟩
  intro x hx
  have expectedParent := run.fallback p.reset hx
  exact ⟨expectedParent,(run.retained hx).1,(run.retained hx).2,
    p.matches_reference x expectedParent⟩

end JsProof.Test262.AsyncGenEnter

import Test262ScopeEvalSyntax

/-!
During a non-strict default initializer, the parameter record precedes
the caller's variable record. A strict direct eval uses a separate record,
discarded here because its only statement creates a local scalar binding.
Empty intervening records with no bindings are omitted from closure chains.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ScopeEval
open Values Objects

def chain : ParameterScope.Chain := [.parameter,.variable,.global]

def Activation.base (p : Activation) : Store :=
  {global := (p.outer,some (.value p.initial)) ::
      p.probes.map (fun name => (name,some (.value .undef))),
   parameter := p.formals.map (fun name => (name,none))}

def Activation.interval (p : Activation) : Interval := [[],p.formals]

def introduce (s : Store) (d : Inner.Declaration) :=
  s.put .variable d.name (some (.value (d.initial.getD .undef)))

def applyPlan (p : Activation) (s : Store) (plan : Plan) : Option Store := do
  guard (plan.declaration.name = p.outer)
  guard (s.slot .variable plan.declaration.name).isNone
  match plan.place with
  | .isolated => some s
  | .caller => some (introduce s plan.declaration)
  | .syntaxError => none

def evaluate (strict : Bool) (p : Activation) (s : Store) :
    Option Text → Option Store
  | none => some s
  | some text => do
    let plan ← perform strict p.interval text
    applyPlan p s plan

inductive Evaluated (p : Activation) (s : Store) : Bool → Option Text → Store → Prop where
  | absent : Evaluated p s strict none s
  | isolated : Performed true p.interval text ⟨d,.isolated⟩ →
      d.name = p.outer → s.slot .variable d.name = none →
      Evaluated p s true (some text) s
  | caller : Performed false p.interval text ⟨d,.caller⟩ →
      d.name = p.outer → s.slot .variable d.name = none →
      Evaluated p s false (some text) (introduce s d)

theorem evaluated {strict p s raw t} (done : evaluate strict p s raw = some t) :
    Evaluated p s strict raw t := by
  cases raw with
  | none => cases done; exact .absent
  | some text =>
    rw [evaluate] at done
    obtain ⟨⟨d,place⟩,parsed,done⟩ := Defaults.splitBind done
    have evidence := performed parsed
    rw [applyPlan] at done
    obtain ⟨_,named,done⟩ := Defaults.splitBind done
    obtain ⟨_,fresh,done⟩ := Defaults.splitBind done
    have newCell : s.slot .variable d.name = none := by
      have free : (s.slot .variable d.name).isNone = true := allowed fresh
      cases h : s.slot .variable d.name with
      | none => rfl
      | some cell => rw [h] at free; cases free
    have source : d.name = p.outer := allowed named
    have proved : Instantiated strict p.interval d.name place := evidence.2
    cases proved with
    | isolated => cases done; exact .isolated evidence source newCell
    | caller => cases done; exact .caller evidence source newCell
    | syntaxError => cases done

/-- A closure created before the eval sees a newly introduced binding on
the next invocation. The previous global cell itself remains unchanged. -/
theorem live_probe {s : Store} {d : Inner.Declaration} {outer : Datum}
    (free : s.slot .parameter d.name = none)
    (fresh : s.slot .variable d.name = none)
    (previous : s.slot .global d.name = some (some (.value outer))) :
    let f := ParameterScope.Closure.mk chain d.name
    f.invoke s = some outer ∧
    f.invoke (introduce s d) = some (d.initial.getD .undef) ∧
    (introduce s d).slot .global d.name = some (some (.value outer)) := by
  have localCell : (introduce s d).slot .variable d.name =
      some (some (.value (d.initial.getD .undef))) :=
    ParameterScope.Store.put_here ..
  have absent : (introduce s d).slot .parameter d.name = none :=
    (s.put_elsewhere (by decide : ParameterScope.Region.parameter ≠ .variable) _ _ _).trans free
  exact ⟨ParameterScope.invoked_iff.mpr
      ⟨_,.parent free (.parent fresh (.here previous)),previous⟩,
    ParameterScope.invoked_iff.mpr ⟨_,.parent absent (.here localCell),localCell⟩,
    (s.put_elsewhere (by decide : ParameterScope.Region.global ≠ .variable) _ _ _).trans previous⟩

theorem strict_isolated {p s text t} (ok : Evaluated p s true (some text) t) :
    t = s ∧ ∃ d, Inner.Parsed text d ∧ d.name = p.outer := by
  cases ok with
  | isolated did same _ => exact ⟨rfl,_,did.1,same⟩
end JsProof.Test262.ScopeEval

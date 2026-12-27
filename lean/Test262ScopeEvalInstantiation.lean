import Test262ScopeEvalInner

/-!
ES2025 19.2.1.1 and 19.2.1.3. The interval contains the fresh eval lexical
record and any intervening declarative records. It stops before the variable
environment. Strict direct eval uses its own isolated variable record.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ScopeEval
open Values Objects

abbrev Interval := List (List String)

def clashes (name : String) : Interval → Bool
  | [] => false
  | frame :: frames => Defaults.Read.present name frame || clashes name frames

inductive Clash (name : String) : Interval → Prop where
  | here : name ∈ frame → Clash name (frame::frames)
  | outer : Clash name rest → Clash name (frame::rest)

theorem clash_iff {x frames} : clashes x frames = true ↔ Clash x frames := by
  induction frames with
  | nil => constructor <;> intro bad <;> cases bad
  | cons frame rest ih =>
    rw [clashes,Bool.or_eq_true,Defaults.Read.present_iff,ih]
    constructor
    · rintro (hit|more)
      · exact .here hit
      · exact .outer more
    · intro conflict
      cases conflict with
      | here hit => exact .inl hit
      | outer more => exact .inr more

inductive Place where
  | isolated | caller | syntaxError
  deriving Repr, DecidableEq

def instantiate (strict : Bool) (frames : Interval) (name : String) : Place :=
  if strict then .isolated
  else if clashes name frames then .syntaxError
  else .caller

inductive Instantiated : Bool → Interval → String → Place → Prop where
  | isolated : Instantiated true frames x .isolated
  | caller : ¬Clash x frames → Instantiated false frames x .caller
  | syntaxError : Clash x frames → Instantiated false frames x .syntaxError

theorem instantiated (strict : Bool) (frames : Interval) (name : String) :
    Instantiated strict frames name (instantiate strict frames name) := by
  cases strict with
  | true => exact .isolated
  | false =>
    rw [instantiate]
    cases result : clashes name frames with
    | true => exact .syntaxError (clash_iff.mp result)
    | false =>
      exact .caller (fun conflict => Bool.false_ne_true (result.symm.trans
        (clash_iff.mpr conflict)))

structure Plan where
  declaration : Inner.Declaration
  place : Place
  deriving Repr

def perform (strict : Bool) (frames : Interval) (text : Text) : Option Plan := do
  let d ← Inner.parse text
  return ⟨d,instantiate strict frames d.name⟩

def Performed (strict : Bool) (frames : Interval) (text : Text) (plan : Plan) : Prop :=
  Inner.Parsed text plan.declaration ∧
    Instantiated strict frames plan.declaration.name plan.place

theorem performed {strict frames text plan}
    (ok : perform strict frames text = some plan) : Performed strict frames text plan := by
  rw [perform] at ok
  obtain ⟨decl,parsed,done⟩ := Defaults.splitBind ok
  cases done
  exact ⟨Inner.parsed parsed,instantiated ..⟩

theorem no_parse {text} (unsupported : Inner.parse text = none)
    (strict : Bool) (frames : Interval) : perform strict frames text = none := by
  rw [perform,unsupported]; rfl

theorem error_evidence {strict frames text decl}
    (cause : Performed strict frames text ⟨decl,.syntaxError⟩) :
    Inner.Parsed text decl ∧ strict = false ∧ Clash decl.name frames := by
  obtain ⟨valid,conflict⟩ := cause
  change Instantiated strict frames decl.name .syntaxError at conflict
  cases conflict with
  | syntaxError hit => exact ⟨valid,rfl,hit⟩
end JsProof.Test262.ScopeEval

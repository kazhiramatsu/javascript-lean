import Test262DynamicDormantMachine

/-!
The very same declaration prefix can precede a genuine import evaluation. The direct theorem delegates that operation to the supplied host. For the dormant fragment, no_call preserves every externally supplied state, even if the host would refuse the request.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicDormant
def environment (strict duplicate : Bool) : Env :=
  if duplicate then {(initial strict) with functions := [⟨strict,none⟩],globals := [(.smoosh,0)]}
  else initial strict

theorem instantiated {σ} (strict duplicate : Bool) (host : Host σ) (x : σ) (ops : List Command) :
    execute host (initial strict) x (prelude strict duplicate ++ ops) =
      execute host (environment strict duplicate) x ops := by
  cases duplicate <;> rfl

theorem direct {σ} (strict duplicate : Bool) (host : Host σ) (x : σ)
    (expr : DynamicSyntax.Expr) :
    execute host (initial strict) x (prelude strict duplicate ++ [.evaluate expr]) =
      (host expr x >>= fun pair =>
        some ({environment strict duplicate with
          completion := some (.promise pair.1),entered := [expr]},pair.2)) := by
  rw [instantiated,execute,step]
  cases h : host expr x with
  | none => rfl
  | some pair => obtain ⟨id,s⟩ := pair; cases duplicate <;> rfl

def Program.final (p : Program) (strict : Bool) :=
  (environment strict p.duplicate).create p.form.place (p.closure strict)

def Program.id (p : Program) := if p.duplicate then 1 else 0

def Program.value (p : Program) (strict : Bool) : Option Result :=
  match p.form.place with
  | .expression => some (.function p.id)
  | _ => if strict then some .directive else none

theorem Program.stored (p : Program) (strict : Bool) :
    (p.final strict).functions = (environment strict p.duplicate).functions ++ [p.closure strict] ∧
    (p.final strict).functions.length = p.id + 1 ∧
    (p.final strict).completion = p.value strict ∧ (p.final strict).entered = [] := by
  obtain ⟨dup,form,_⟩ := p
  cases dup <;> cases form <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem Program.no_call {σ} (p : Program) (strict : Bool) (host : Host σ) (x : σ) :
    p.eval strict host x = some (p.final strict,x) := by
  rw [eval,code,instantiated]
  rfl

theorem Program.duplicate_preserved (form : Form) (body : DynamicSyntax.Expr) (strict : Bool) :
    let p : Program := ⟨true,form,body⟩
    let t := p.final strict
    (.smoosh,0) ∈ t.globals ∧
    t.functions = [⟨strict,none⟩,p.closure strict] := by
  cases form <;> first | exact ⟨.head _,rfl⟩ | exact ⟨.tail _ (.head _),rfl⟩

structure Normal (strict : Bool) (p : Program) : Prop where
  grammar : ∀ suffix ∈ p.body.tails, Negative.Imports.Permitted strict suffix.site
  unused : ∀ {σ} (host : Host σ) (x : σ), p.eval strict host x = some (p.final strict,x)
  stored : (p.final strict).functions =
    (environment strict p.duplicate).functions ++ [p.closure strict]
  completion : (p.final strict).completion = p.value strict
  requests : (p.final strict).entered = []

theorem Program.normal (p : Program) (strict : Bool) : Normal strict p := by
  obtain ⟨heap,_,result,none⟩ := p.stored strict
  exact ⟨p.body.permitted strict,p.no_call strict,heap,result,none⟩

end JsProof.Test262.DynamicDormant

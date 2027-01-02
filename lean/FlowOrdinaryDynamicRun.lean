import FlowOrdinaryDynamicUnicode

/-!
The final typeof guard reads the actual global data descriptor.
Every successful observation contains the very same global object
as the VM's continuation. No final heap is supplied as evidence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.OrdinaryDynamicComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique declare declare_eq)
open Objects (Object)
open Values (Text)
open GeneratorMeta (V key str ascii)
open FunctionAccess (Mode)
open LexicalDynamic (Frame Generated mapped freshRealm created)
open LexicalDynamicComposition (construct construct_eq generated generated_eq)
open EvalObject (put put_eq)
open OrdinaryDynamic (Report Site Scope assignment nameKey aliasKey required)
variable {A B : Type} {h t u : Object} {s : Site} {caller strict : Bool}
  {p : OrdinaryDynamic.Program} {r : Report} {aliasing : Bool}

def inspect (aliasing strict : Bool) (want : Text) : Code Object Report :=
  (projected aliasing strict).bind fun _ =>
  (EvalObject.value (if aliasing then aliasKey else nameKey)).bind fun v =>
    require (v = created) <| insist (decide (want = ascii "function")) <|
      .read fun g => .done
        {global := g,completion := .undef,metadata := some OrdinaryDynamic.decl,
         bound := some v,guards := 1}

theorem inspect_eq (aliasing strict want) : effect (inspect aliasing strict want) freshRealm =
    (OrdinaryDynamic.inspect aliasing strict want).map pack := by
  rw [inspect,sequence,projected_eq,OrdinaryDynamic.inspect]
  cases OrdinaryDynamic.projected aliasing strict with
  | none => rfl
  | some z =>
    obtain ⟨g,w⟩ := z
    dsimp only [Option.map,Bind.bind,Option.bind,swap]
    rw [sequence,EvalObject.value,effect]
    cases g.own (if aliasing then aliasKey else nameKey) with
    | none => rfl
    | some d =>
      cases d with
      | accessor => rfl
      | data v =>
        dsimp only [effect,Bind.bind,Option.bind]
        rw [require,guard]
        by_cases h : v = created
        · rw [ite_eq_left h,ite_eq_left h]
          cases decide (want = ascii "function") <;> rfl
        · rw [ite_eq_right h,ite_eq_right h];rfl

def run (strict : Bool) : OrdinaryDynamic.Program → Code Object Report
  | .build s d n => compile s strict d n
  | .arguments d => reject strict d
  | .unicode aliasing want => inspect aliasing strict want

theorem run_eq (strict p) : effect (run strict p) freshRealm =
    (OrdinaryDynamic.run strict p).map pack := by
  cases p with
  | build => exact compile_eq ..
  | arguments => exact reject_eq ..
  | unicode => exact inspect_eq ..

theorem run_iff : Trace (run strict p) freshRealm r t ↔
    OrdinaryDynamic.run strict p = some r ∧ t = r.global := by
  rw [Trace,trace_iff,run_eq]
  constructor
  · cases OrdinaryDynamic.run strict p with
    | none => intro no; cases no
    | some a => intro ok;cases ok; exact ⟨rfl,rfl⟩
  · rintro ⟨ok,rfl⟩;rw [ok];rfl

theorem continuation {k : Report → Code Object A} {out} :
    Trace ((run strict p).bind k) freshRealm out t ↔
      ∃ r, OrdinaryDynamic.run strict p = some r ∧ Trace (k r) r.global out t := by
  rw [bind_iff]
  constructor
  · rintro ⟨r,u,ran,more⟩
    obtain ⟨ok,rfl⟩ := run_iff.mp ran
    exact ⟨r,ok,more⟩
  · rintro ⟨r,ok,more⟩
    exact ⟨r,r.global,run_iff.mpr ⟨ok,rfl⟩,more⟩

end JsProof.Test262.OrdinaryDynamicComposition

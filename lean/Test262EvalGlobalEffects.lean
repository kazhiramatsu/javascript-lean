import Test262EvalGlobalParse
import Test262EvalGlobalProbe

/-!
Expand a successful source test to the before, installed, saved, initialized and post-probe states. Saved function identity and callability do not depend on the descriptor surviving the helper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalGlobal
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)
open AnnexEval (State Literal)
open AnnexOverwrite (globalId)
open AnnexProperty (view self allowed permit)
open Objects.Properties (Fields Applied)
open AsyncFromSync (booleanToken endObject)

def Scenario.strict (p : Scenario) (caller : Bool) :=
  (Site.mk caller p.call.direct).strict false

def run (caller : Bool) (p : Scenario) : Option State := do
  let s ← begin p
  let (.normal v,w) ← evaluate p.call.direct (p.strict caller) p.code s | none
  let z ← verify w p.claim
  guard (z.globals.own (key "initial") = some (.data v true true false))
  guard (checks z v p.claim)
  pure z

structure Witness (caller : Bool) (p : Scenario) (s t u w z : State) (v : V) : Prop where
  ready : begin p = some s
  applied : Evaluated p.call.direct (p.strict caller) p.code s v t u w
  checked : Validated w p.claim z
  identity : z.globals.own (key "initial") = some (.data v true true false)
  assertions : Checks z v p.claim

theorem run_iff {caller p z} : run caller p = some z ↔ ∃ s t u w v, Witness caller p s t u w z v := by
  constructor
  · intro ok
    obtain ⟨s,ready,ok⟩ := unpack ok
    obtain ⟨⟨_,w⟩,call,ok⟩ := unpack ok
    obtain ⟨v,t,u,rfl,applied⟩ := evaluate_iff.mp call
    obtain ⟨_,probe,ok⟩ := unpack ok
    obtain ⟨_,slot,ok⟩ := unpack ok
    obtain ⟨_,assertions,ok⟩ := unpack ok
    cases ok
    exact ⟨s,t,u,w,v,ready,applied,verify_iff.mp probe,allowed slot,
      checks_iff.mp (allowed assertions)⟩
  · rintro ⟨s,t,u,w,v,q⟩
    exact repack q.ready (repack (evaluate_iff.mpr ⟨v,t,u,rfl,q.applied⟩)
      (repack (verify_iff.mpr q.checked) (repack (permit q.identity)
        (repack (permit (checks_iff.mpr q.assertions)) rfl))))

theorem Witness.saved_callable {caller p s t u w z v} (ok : Witness caller p s t u w z v)
    {b} (chosen : p.code.selected = some b) :
    v = .object (AnnexEval.allocate s b).1 ∧
    AnnexEval.own z.globals "initial" = some v ∧
    AnnexEval.invoke z v = some b.value := by
  obtain ⟨_,slot,called⟩ := created_function chosen ok.applied.installed
  have id : p.code.name = "f" := by
    cases h : p.code <;> rw [h] at chosen <;> first | rfl | cases chosen
  have loaded := ok.applied.loaded
  rw [id] at loaded
  have eq := Option.some.inj (loaded.symm.trans slot)
  have same : u = w := by
    have init := ok.applied.initialized
    cases h : p.code <;> rw [h] at chosen init <;> first | exact Option.some.inj init | cases chosen
  refine ⟨eq,repack ok.identity rfl,?_⟩
  rw [ok.checked.frame,← same,ok.applied.stored.frame,eq]
  exact called

theorem Witness.delivered {caller p s t u w z v} (ok : Witness caller p s t u w z v)
    (arg : inner p.call.text = some p.code) :
    EvalResult.Performs engine true ⟨caller,p.call.direct⟩
      (.primitive (.text p.call.text)) s (.normal v) w :=
  .complete (directive := false) (body := p.code) (c := .normal v) rfl rfl
    (repack arg rfl) (evaluate_iff.mpr ⟨v,t,u,rfl,ok.applied⟩)

def works (caller : Bool) (p : Scenario) := (run caller p).isSome
def Observed (caller : Bool) (p : Scenario) := ∃ z s t u w v, Witness caller p s t u w z v

theorem works_iff {caller p} : works caller p = true ↔ Observed caller p := by
  constructor
  · intro ok
    cases h : run caller p with
    | none => rw [works,h] at ok; cases ok
    | some g => exact ⟨g,run_iff.mp h⟩
  · rintro ⟨g,h⟩
    rw [works,run_iff.mpr h]
    rfl

def check (p : Program) :=
  match p.mode with
  | .both => works false p.test && works true p.test
  | .sloppy => works false p.test
  | .strict => works true p.test

theorem check_iff (p : Program) :
    check p = true ↔ ∀ strict, p.mode.includes strict = true → Observed strict p.test := by
  obtain ⟨mode,test⟩ := p
  cases mode with
  | both =>
    change (works false test && works true test) = true ↔ ∀ b, true = true → Observed b test
    rw [Bool.and_eq_true,works_iff,works_iff]
    exact ⟨fun ⟨a,b⟩ strict _ => by cases strict; exact a; exact b,
      fun h => ⟨h false rfl,h true rfl⟩⟩
  | strict =>
    change works true test = true ↔ ∀ b, b = true → Observed b test
    rw [works_iff]
    exact ⟨fun h _ mode => by cases mode; exact h,fun h => h true rfl⟩
  | sloppy =>
    change works false test = true ↔ ∀ b, (!b) = true → Observed b test
    rw [works_iff]
    exact ⟨fun h b mode => (by cases b; exact h; cases mode),fun h => h false rfl⟩

end JsProof.Test262.EvalGlobal

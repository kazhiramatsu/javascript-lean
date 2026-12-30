import Test262SmClassPrototypeReject
import Test262SmClassPrototypeLoop

/-!
A Script declaration and a lexically named class expression initialize two different constructors. Iteration compares their prototypes. Only a completed loop can reach the six separate direct evaluations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassPrototype
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held)


open TargetSuper (fresh materialized origin constructor proto)

def first := fresh origin "a" 0 SmClassMembers.start
def second := fresh origin "b" 0 first
def p₁ := SmClassMembers.start.nodes.length
def p₂ := first.nodes.length

theorem classes :
    second.node p₁ = some (proto (some 0) (p₁+1)) ∧
    second.node (p₁+1) = some (constructor "a" 0 1 p₁) ∧
    second.node p₂ = some (proto (some 0) (p₂+1)) ∧
    second.node (p₂+1) = some (constructor "b" 0 1 p₂) ∧ p₁ ≠ p₂ := by
  have a := materialized origin "a" 0 SmClassMembers.start
  have b := materialized origin "b" 0 first
  refine ⟨b.2.2.2.2 _ _ a.2.2.1,b.2.2.2.2 _ _ a.2.2.2.1,b.2.2.1,b.2.2.2.1,?_⟩
  intro eq
  have exists₁ : first.node p₁ = some (proto (some 0) (p₁+1)) := a.2.2.1
  have missing₂ : first.node p₂ = none := b.1
  rw [← eq,exists₁] at missing₂
  cases missing₂

def known := [p₁+1,p₂+1]

def run (p : Program) : Option State := do
  let w ← loop (observe p.goal p.data) second known
  execute ⟨w.heap,HarnessSelf.initial⟩ p.attempts

def Ran (p : Program) (s : State) :=
  ∃ w, Loop (Observed p.goal p.data) second known w ∧
    Caught ⟨w.heap,HarnessSelf.initial⟩ p.attempts s

theorem run_iff {p s} : run p = some s ↔ Ran p s := by
  constructor
  · intro ok
    obtain ⟨w,iter,ok⟩ := unpack ok
    exact ⟨_,(loop_iff observe_iff).mp iter,(execute_iff SmIntrinsicError.initial).mp ok⟩
  · rintro ⟨_,iter,done⟩
    exact repack ((loop_iff observe_iff).mpr iter) ((execute_iff SmIntrinsicError.initial).mpr done)

def approved (p : Program) := (run p).isSome
def Runs (p : Program) := ∃ s, Ran p s

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    unfold approved at ok
    cases step : run p with
    | none => rw [step] at ok;cases ok
    | some s => exact ⟨s,run_iff.mp step⟩
  · rintro ⟨s,r⟩
    rw [approved,run_iff.mpr r]
    rfl

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmClassPrototype

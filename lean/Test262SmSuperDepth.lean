import Test262SmSuperDepthLookup

/-!
Three calls preserve their distinct receiver identities and inherited properties. The final expected text is checked against the actual lookup in the post-write heap, at arbitrary exact iteration counts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperDepth
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration
open SmSuperHome (Creates creates putMethod)
open SmSuperDelete (ctor superCall method same endCheck)
open SmSuperDispatch (number)
open SmSuperSpread (cls)
open SmTargetCall (loopHead counter)
open SmSuperHome (construct dispatch)
def approved (p : Program) := decide (p.rounds ≤ 2^53) &&
  HarnessSelf.equal (payload p.label) (payload p.expected)

def Observed (p : Program) (s : Current) :=
  Get deny (finalHeap s.heap s.top) s.heap.nodes.length (key "x") (.object s.heap.nodes.length)
    (1+(p.rounds+1)+1) (.normal (payload p.expected),finalHeap s.heap s.top)

structure Runs (p : Program) : Prop where
  original : Setup
  initialCall : Calls born 15 12 14
  constructorAlias : Rerouted
  secondCall : Calls second 19 16 18
  seed : Finds finishBoth 7 "prototype" 6 1 ∧
    Objects.Set deny finishBoth 6 (key "x") (payload p.label) (.object 6) 2
    (.normal true,seeded p.label)
  safe : p.rounds ≤ 2^53
  long : ∃ t, Installed p.label p.rounds t ∧ Executed p.label t.heap (p.rounds+1) t.top ∧
    Observed p t

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq,HarnessSelf.same_iff]
  constructor
  · rintro ⟨bounded,eq⟩
    obtain ⟨t,installed⟩ := install_all p.label bounded
    have done := installed.links.executed
    refine ⟨setup,first_calls,rerouted,second_calls,seed _,bounded,t,installed,done,?_⟩
    unfold Observed
    rw [← eq]
    exact done.inherited
  · intro ok
    obtain ⟨t,_,e,claim⟩ := ok.long
    refine ⟨ok.safe,?_⟩
    have same := e.inherited.deterministic claim
    exact Completion.normal.inj (Prod.mk.inj same).1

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

end JsProof.Test262.SmSuperDepth

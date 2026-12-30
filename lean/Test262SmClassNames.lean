import Test262SmClassNamesCheck
import Test262Reflexivity

/-!
Conditional diagnostic for a renderer-sensitive computed setter. The certified alternatives distinguish a successful terminal assertion from a fresh realm with the same matcher but a different key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassNames
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open SmIntrinsicError (Ready Checked next)
open SmMethodLiteral (Slice Command expectation GeneratedCheck)
open SmStrictRebind (less)
open SmMethodLiteral.Generated (name label stem)

open RegExpDisplay (Render)
open SmMethodLiteral (Increment)
open SmTargetCall (Rounds)
open Protected (target box object trap empty)
open Assign (indexKey)

structure LiteralEffects : Prop where
  lookup : ∀ strict, Scope.readFault strict Scope.empty "field1" ∧
    Scope.absent strict Scope.empty "field1" ∧ Scope.Second strict
  increments : Increment 0 "foo1" ∧ Increment 1 "foo2" ∧ Increment 2 "foo3"
  symbols : SmMethodLiteral.uniqueKey ≠ SmMethodLiteral.registeredKey ∧
    Access.keyB ≠ SmMethodLiteral.uniqueKey ∧ Access.keyB ≠ SmMethodLiteral.registeredKey
  blocked : Protected.Poisoned
  first : SmMethodYield.Written empty target (key "x") (num 0) (box (num 0)) ∧
    Get trap (box (num 0)) target (key "x") (.object target) 3 (.normal (num 0),box (num 0))
  second : SmMethodYield.Written empty target (key "x") (num 1) (box (num 1)) ∧
    SmMethodYield.Written (box (num 1)) target (key "x") (num 2)
      (Protected.redefined (num 1) (num 2)) ∧
    Get trap (Protected.redefined (num 1) (num 2)) target (key "x") (.object target) 3
      (.normal (num 2),Protected.redefined (num 1) (num 2))
  array : Rounds 3 Storage.Each 0 3 Storage.initial (Storage.heap 3)
  retrieved : Storage.Observed 0 ∧ Storage.Observed 1 ∧ Storage.Observed 2
  records : Rounds 8 Storage.Entry 0 8 (Storage.row 0) (Storage.row 8)
  dense : Rounds 9 Storage.See 1 8 (Storage.page (Storage.row 8)) (Storage.page (Storage.row 8))
  sparse : Objects.Properties.Applied (Storage.row 8) (indexKey 3000)
      (.full (.fresh (num 2999))) Storage.extra ∧
    Rounds 9 Storage.See 1 8 (Storage.page Storage.extra) (Storage.page Storage.extra) ∧
    Get trap (Storage.page Storage.extra) target (indexKey 3000) (.object target)
      3 (.normal (num 2999),Storage.page Storage.extra)
  text : Access.Checked Access.single Access.keyA 9 10 3 5 2
  symbol : Access.Checked Access.repeated Access.keyB 12 11 5 7 4

theorem observed : LiteralEffects :=
  ⟨Scope.checked,⟨SmMethodLiteral.first,SmMethodLiteral.second,SmMethodLiteral.third⟩,
    by decide,Protected.poisoned,
    ⟨(Protected.own _).1,(Protected.own _).2.1⟩,
    ⟨(Protected.own _).1,Protected.twice.1,Protected.twice.2.1⟩,
    Storage.loop,⟨Storage.result.1,Storage.result.2.1,Storage.result.2.2.1⟩,Storage.entries,
    Storage.small,Storage.sparse,Access.initial,Access.overwritten⟩

structure Runs (p : Program) : Prop where
  checks : p.expected = true
  errors : ∃ t, Failures p t ∧ t.nodes.length = start.nodes.length + 53
  plain : SmMethodLiteral.All p.plain
  actions : LiteralEffects
  evaluated : p.growth = true ∧ Eval.Finished p.middle.generated.size
  yielded : Pause.Completed p.row
  sequence : Sequence.Steps Protected.empty [] Sequence.parts Sequence.afterD p.log
  finish : ∀ r : Render, r Display.atom = ascii "x" →
    Display.Ended r "x" (num 3) ∧ p.last = [1,2,3] ∧ HarnessSelf.equal (num 3) (num 3) = true
  alternative : ∀ r : Render, Display.Ended (Display.escape r) "[x]" (str "FAIL") ∧
    HarnessSelf.equal (str "FAIL") (num 3) = false

theorem approved_iff {p : Program} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    obtain ⟨earlier,growth⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨part,checks⟩ := Bool.and_eq_true_iff.mp earlier
    obtain ⟨initial,pause⟩ := Bool.and_eq_true_iff.mp part
    obtain ⟨errors,plain⟩ := Bool.and_eq_true_iff.mp initial
    obtain ⟨t,trace⟩ := failure_iff.mp errors
    obtain ⟨_,_,_,_,_,_,_,_,log,last⟩ := of_decide_eq_true checks
    refine ⟨checks,⟨t,trace,trace.count checks⟩,SmMethodLiteral.all_iff.mp plain,observed,
      ⟨growth,Eval.finished (of_decide_eq_true growth).2.1⟩,Pause.done_iff.mp pause,?_,
      fun _ yes => ⟨Display.exact _ yes,last,rfl⟩,fun r => ⟨(Display.counter r).1,rfl⟩⟩
    rw [log]
    exact Sequence.ordered.1
  · intro ok
    obtain ⟨t,trace,_⟩ := ok.errors
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨failure_iff.mpr ⟨t,trace⟩,SmMethodLiteral.all_iff.mpr ok.plain⟩,
        Pause.done_iff.mpr ok.yielded⟩,ok.checks⟩,ok.evaluated.1⟩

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

end JsProof.Test262.SmClassNames

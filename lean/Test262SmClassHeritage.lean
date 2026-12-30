import Test262SmClassHeritageRun
import Test262SmClassReject

/-!
Two dynamic, two primitive and two bad-prototype failures share a harness exception projection. The class heap contains the two completed array loops and the prototype mutation that forces the last two failures.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassHeritage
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
open SmClassPrototype (Loop loop loop_iff)

def approved (p : Program) :=
  accepted false p.declaration && accepted true p.expression && (run p).isSome

structure Runs (p : Program) : Prop where
  declaration : Parsed false p.declaration
  expression : Parsed true p.expression
  beforeGet : Sine
  effects : ∃ t, Executed p t
  caught : ∃ w, SmClassReject.Caught 6 HarnessSelf.initial w

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  unfold approved
  simp only [Bool.and_eq_true_iff,accepted_iff]
  constructor
  · rintro ⟨⟨a,b⟩,ok⟩
    cases h : run p with
    | none => rw [h] at ok;cases ok
    | some t => exact ⟨a,b,invalidSin,⟨_,run_iff.mp h⟩,SmClassReject.checked 6 SmIntrinsicError.initial⟩
  · rintro ⟨a,b,_,⟨_,done⟩,_⟩
    exact ⟨⟨a,b⟩,congrArg Option.isSome (run_iff.mpr done)⟩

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


theorem Pass.observed (ok : Pass strict source) :
    ∃ ts p t w, LexedWith lex strict source ts ∧ parse ts = some p ∧
      Parsed false p.declaration ∧ Parsed true p.expression ∧ Sine ∧ Executed p t ∧
      ClassDefinition.Selected (gate true) t (.object nope) (.typeError,t) ∧
      SmClassReject.Caught 6 HarnessSelf.initial w ∧
      w.nodes.length = HarnessSelf.initial.nodes.length + 6 := by
  obtain ⟨ts,p,read,hit,x,y,math,⟨t,exec⟩,w,errors⟩ := ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,late⟩ := exec.both
  exact ⟨ts,p,t,w,read,hit,x,y,math,exec,late,errors,errors.post.1⟩

end JsProof.Test262.SmClassHeritage

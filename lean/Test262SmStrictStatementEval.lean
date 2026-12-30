import Test262SmStrictStatementRead
import Test262AnnexEvalBindings

/-!
The direct-eval branch of the non-strict helper observes normal completion only. A declaration keeps the preceding directive value when one was injected. Sloppy block evaluation creates an initially undefined variable before copying the block closure. The outer activation cannot observe any of these private cells.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictStatement
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open SmStrictSyntax (Shape Request Probe Decoded analyze mode prologue)

open AnnexEval (State Installed Instantiated allocate invoke ensure instantiate publish get)
open GeneratorMeta (str V)

-- An activation of completesNormally has a parameter "code", no "f" and
-- no intervening lexical binding of "f". The caller's frame is restored
-- at the end of this helper call. Var and lexical cells are projected.
def activation (s : State) := {s with locals := {}}
def leave (s t : State) := {t with locals := s.locals}

def block : AnnexEval.Block := ⟨.block,.undef⟩

def stage (strict grouped : Bool) (s : State) : Option State := do
  let x := activation s
  if grouped then
    if strict then
      pure (AnnexEval.enter x .undef).state
    else
      let u ← instantiate .caller true [.block block] x
      AnnexEval.executeBlock .caller block u
  else
    -- This local slot is private to the eval when strict and in the
    -- fresh helper activation otherwise. Both are discarded by leave.
    instantiate .caller true [.declare .undef] x

def allocated (s : State) := (allocate (activation s) .undef).2
def closure (s : State) := Objects.Value.object (allocate (activation s) .undef).1

def Bound (strict grouped : Bool) (s t : State) :=
  let x := activation s
  match grouped,strict with
  | false,_ => Instantiated .caller true [.declare .undef] x t ∧
      AnnexEval.get t .caller .f = some (closure s)
  | true,false => ∃ u, Instantiated .caller true [.block block] x u ∧
      AnnexEval.get u .caller .f = some Objects.Value.undef ∧ Installed .caller .undef u t ∧
      AnnexEval.get t .caller .f = some (AnnexEval.enter u .undef).localF
  | true,true => t = (AnnexEval.enter x .undef).state ∧
      AnnexEval.get t .caller .f = none ∧ AnnexEval.invoke t (AnnexEval.enter x .undef).localF = some Objects.Value.undef

theorem staged (strict grouped : Bool) (s : State) :
    ∃ t, stage strict grouped s = some t ∧ Bound strict grouped s t ∧
      leave s t = leave s (allocated s) := by
  cases grouped with
  | false =>
    cases strict <;> exact ⟨_,rfl,⟨AnnexEval.instantiate_iff.mp rfl,rfl⟩,rfl⟩
  | true =>
    cases strict with
    | false =>
      let u := {(activation s) with locals := {main:=some Objects.Value.undef}}
      refine ⟨_,rfl,⟨u,AnnexEval.instantiate_iff.mp rfl,rfl,?_,rfl⟩,rfl⟩
      exact AnnexEval.publish_iff.mp rfl
    | true => exact ⟨_,rfl,⟨rfl,rfl,AnnexEval.newly_callable _ .undef⟩,rfl⟩

def output (strict : Bool) : EvalResult.Completion :=
  if strict then .normal (str "use strict") else .empty

def asEval : Form → Option (EvalResult.Decoded Bool)
  | ⟨m,none,.body,.declaration⟩ => some (.body m false)
  | ⟨m,none,.block,.declaration⟩ => some (.body m true)
  | _ => none

def run (direct strict grouped : Bool) (s : State) : Option (EvalResult.Completion × State) := do
  guard direct
  let t ← stage strict grouped s
  pure (output strict,leave s t)

def engine : EvalResult.Engine Bool State :=
  ⟨fun text => (analyze shape text).bind asEval,run⟩

def Completed (code : Text) (m grouped : Bool) (s : State) :=
  (∃ t, Bound m grouped s t ∧ leave s t = leave s (allocated s)) ∧
  EvalResult.Performs engine true ⟨false,true⟩ (.primitive (.text code))
    s (EvalResult.transfer (output m)) (leave s (allocated s)) ∧
  (leave s (allocated s)).globals = s.globals ∧
  (leave s (allocated s)).locals = s.locals ∧
  AnnexEval.invoke (leave s (allocated s)) (closure s) = some Objects.Value.undef

theorem completed {code m grouped f} (read : Decoded shape code f)
    (site : asEval f = some (.body m grouped)) (s : State) : Completed code m grouped s := by
  obtain ⟨t,go,bound,restore⟩ := staged m grouped s
  have parsed : engine.parse code = some (.body m grouped) := by
    change (analyze shape code).bind _ = _
    rw [SmStrictSyntax.decoded_iff.mpr read]
    exact site
  have done : run true m grouped s = some (output m,leave s (allocated s)) := by
    unfold run
    exact GeneratorMeta.repack (x:=()) rfl (GeneratorMeta.repack go (by rw [restore];rfl))
  exact ⟨⟨t,bound,restore⟩,.complete (text:=code) rfl rfl parsed done,
    rfl,rfl,AnnexEval.newly_callable (activation s) .undef⟩

theorem normal (m : Bool) : ∃ v, EvalResult.transfer (output m) = .normal v := by
  cases m <;> exact ⟨_,rfl⟩

end JsProof.Test262.SmStrictStatement

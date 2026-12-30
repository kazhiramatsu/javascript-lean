import Test262SmSuperRouteWorld
import Test262Reflexivity

/-!
The two derived forms are tested under all five superclasses. A successful Script includes the handler assignment and the final helper call, which completes with undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperRoute
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open Objects.Proxies
open SmSuperDispatch (Form)

def approved (p : Program) := (scenarios p).isSome
def Runs (p : Program) := ∃ t, History p t

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    unfold approved at ok
    cases run : scenarios p with
    | none => rw [run] at ok;cases ok
    | some t => exact ⟨t,scenarios_iff.mp run⟩
  · rintro ⟨_,hist⟩
    unfold approved
    rw [scenarios_iff.mpr hist];rfl

theorem preserves_target {p r h t} (ran : Tested p r h t) :
    ∃ u, Trial r h .explicit p.explicit u ∧ Trial r u .implicit p.implicit t ∧
      (∃ a, Validated r.expected
        (CallTarget.enter r.function (fresh h) (input h p.explicit) (some a))) ∧
      (∃ b, Validated r.expected
        (CallTarget.enter r.function (fresh u) (input u p.implicit) (some b))) := by
  obtain ⟨u,first,second⟩ := ran
  obtain ⟨a,_,va,_⟩ := first.execution.2
  obtain ⟨b,_,vb,_⟩ := second.execution.2
  exact ⟨u,first,second,⟨a,va⟩,⟨b,vb⟩⟩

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

end JsProof.Test262.SmSuperRoute

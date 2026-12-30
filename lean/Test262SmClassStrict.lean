import Test262SmClassStrictRun

/-!
Source-to-trace result in either Script mode. The totality proof is independent of the six RHS values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassStrict
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held)

open SmClassPrototype (same endCheck verify verify_iff)

open SmSuperAccess (hooks constant)
open SmSuperAbsent (Caught caught after)


def approved (p : Program) := (execute (schedule p) start).isSome

def Runs (p : Program) := ∃ t, Trace (schedule p) start t

theorem admitted (p : Program) : Runs p := by
  obtain ⟨_,steps,_⟩ := total (schedule p) initial
  exact ⟨_,steps⟩

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro _
    exact admitted p
  · rintro ⟨_,steps⟩
    unfold approved
    rw [steps.done]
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

end JsProof.Test262.SmClassStrict

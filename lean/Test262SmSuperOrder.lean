import Test262SmSuperOrderThrow

/-!
The source shape prescribes both observations. For any valid names the first construction retains its initial superclass and the second propagates the argument's exact exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperOrder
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
open SmSuperDispatch (Plan Error Arguments Changed update update_iff sin ops lookup)
open FunctionNew (ordinary)

-- The grammar fixes the evaluation tree. The constructor, class and
-- helper names are the only varying data. Both runs are derived below
-- uniformly for all choices of those names, including non-pinned inputs.
def approved (p : Program) := fresh p

structure Runs (p : Program) : Prop where
  distinct : fresh p = true
  captured : Switch p
  interrupted : Thrown p
  result : TryFlow.run .undef evaluate (some (check 8)) none (localFn p) =
    some (.returned .undef,raised p)

theorem approved_iff {p} : approved p = true ↔ Runs p :=
  ⟨fun ok => ⟨ok,switched p,before_validation p,
      TryFlow.run_iff.mpr (before_validation p).delivered⟩,fun ran => ran.distinct⟩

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

end JsProof.Test262.SmSuperOrder

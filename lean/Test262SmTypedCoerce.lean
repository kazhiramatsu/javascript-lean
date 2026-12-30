import Test262SmTypedCoerceCalls

/-!
ECMA-262 2025 §§10.4.5.4, 10.4.5.6 and 10.4.5.18. The shared same-receiver Set path succeeds with the incremented closure state but no write. Reflect.defineProperty returns false while retaining the counter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedCoerce
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)


open Values (Number)
open SmClassMembers (same endCheck)
open SmStrictRebind (less)
open SmTargetCall (Rounds)
open TypedArrayWrite (Layout State)

def approved (p : Program) := p.ordinary.good && p.reflect.good && p.define.good

def Runs (p : Program) :=
  ∀ le : Bool, ∃ a b c,
    Invocations p.ordinary le a ∧ Invocations p.reflect le b ∧ Invocations p.define le c

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨x,y⟩,z⟩ le
    obtain ⟨a,i⟩ := (invocation_iff (le:=le)).mp x
    obtain ⟨b,j⟩ := (invocation_iff (le:=le)).mp y
    obtain ⟨c,k⟩ := (invocation_iff (le:=le)).mp z
    exact ⟨a,b,c,i,j,k⟩
  · intro ok
    obtain ⟨a,b,c,i,j,k⟩ := ok false
    exact ⟨⟨invocation_iff.mpr ⟨a,i⟩,invocation_iff.mpr ⟨b,j⟩⟩,invocation_iff.mpr ⟨c,k⟩⟩

theorem no_commit {n i le} (action : Applied n i le) :
    (before i).bytes = (before (i+1)).bytes ∧
    (before i).capacity = (before (i+1)).capacity ∧
    (before i).heap.nodes = (before (i+1)).heap.nodes ∧
    (before (i+1)).heap.extra = (before i).heap.extra + 1 ∧
    TypedArrayWrite.setIndexed cast dispatch (view le) (before i) (key "0") arg
      TypedArrayStates.target = some (.normal true,before (i+1)) :=
  ⟨rfl,rfl,rfl,rfl,action.set⟩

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

end JsProof.Test262.SmTypedCoerce

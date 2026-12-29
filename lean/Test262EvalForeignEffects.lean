import Test262EvalForeignRoute

/-!
An arbitrary outer string survives any admitted foreign evaluation. The IIFE assigns the value found through its captured global x and returns. The final result is read from the original global environment. The two realm-local x descriptors have different deletion flags.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalForeign
open Values (Text)
open GeneratorMeta (V key ascii num unpack repack)
open Objects.Compound
open FunctionNew.Read (Reader)
open AsyncFromSync (take textToken)
open EvalResult (Site Engine)
open EvalCells (Store root top localId localFrame inside readValue read_iff_value)
open EvalOtherRealm (Realm Realms evalId otherRef otherEvalRef fresh reference)
open AnnexProperty (allowed permit)

def before (outer : Text) : Realms := ⟨home outer,fresh⟩
def after (outer remote : Text) : Realms := ⟨home outer,away remote⟩

def Imported (outer : Text) :=
  launch outer = some (home outer) ∧
  readValue (home outer) inside localFrame "eval" = some (.object otherEvalRef) ∧
  readValue (home outer) top root "eval" = some (.object evalId) ∧
  loading (home outer) = some otherEvalRef ∧ otherEvalRef ≠ evalId

def Evaluated (outer code remote : Text) (caller : Bool) :=
  EvalResult.Performs engine true ⟨caller,false⟩ (text code) fresh (.normal .undef) (away remote) ∧
    dispatch (before outer) caller code = some (after outer remote)

theorem selected {code remote : Text} (parsed : inner code = some remote)
    (outer : Text) (caller : Bool) : Imported outer ∧ Evaluated outer code remote caller := by
  have codeRead : engine.parse code = some (.body false remote) := repack parsed rfl
  have runs : EvalResult.perform engine true ⟨caller,false⟩ (text code) fresh =
      some (.normal .undef,away remote) :=
    EvalResult.completed (c:=.empty) codeRead rfl
  exact ⟨⟨launched outer,localEval outer⟩,EvalResult.perform_iff.mp runs,
    repack (localEval outer).2.2.1 (repack (permit EvalOtherRealm.imported.2.2.2)
      (repack EvalOtherRealm.fresh_pair.2.2.2.2.2.2.1 (repack (permit rfl) (repack runs rfl))))⟩

theorem isolated {outer code caller result}
    (ran : dispatch (before outer) caller code = some result) :
    result.home = home outer := by
  obtain ⟨i,lookup,ok⟩ := unpack ran
  change loading (home outer) = _ at lookup
  rw [(localEval outer).2.2.1] at lookup
  cases lookup
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨r,k⟩,ref,ok⟩ := unpack ok
  rw [EvalOtherRealm.fresh_pair.2.2.2.2.2.2.1] at ref
  cases ref
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨c,t⟩,_,ok⟩ := unpack ok
  cases c with
  | normal v =>
    cases v with
    | primitive d =>
      cases d with
      | undef => cases ok; rfl
      | _ => cases ok
    | _ => cases ok
  | _ => cases ok

def save (s : Store) : Option Store := do
  let v ← readValue s inside root "x"
  let g ← LexicalDynamic.put s.script.globals (key "result") v
  pure {s with memory := [],script := {s.script with globals := g}}

def finalState (outer : Text) : Store :=
  let u := installed (home outer) "result" (text outer) false
  {u with memory := []}

structure Observed (outer remote expected : Text) : Prop where
  localX : readValue (home outer) inside root "x" = some (text outer)
  assigned : save (home outer) = some (finalState outer)
  result : readValue (finalState outer) top root "result" = some (text expected)
  fixed : (finalState outer).script.globals.own (key "x") =
    some (.data (text outer) true true false)
  remoteX : (away remote).script.globals.own (key "x") =
    some (.data (text remote) true true true)
  absent : (away remote).script.globals.own (key "result") = none

theorem observe (outer remote : Text) : Observed outer remote outer := by
  have localX : readValue (home outer) inside root "x" = some (text outer) :=
    read_iff_value.mpr ⟨(home outer).heap,Env.resolve_iff.mp rfl,rfl⟩
  have result : readValue (finalState outer) top root "result" = some (text outer) :=
    read_iff_value.mpr ⟨(finalState outer).heap, Env.resolve_iff.mp rfl,rfl⟩
  exact ⟨localX,repack localX rfl,result,rfl,rfl,rfl⟩

theorem Observed.eq {outer remote expected : Text} (ok : Observed outer remote expected) :
    outer = expected := by
  have val := Option.some.inj ((observe outer remote).result.symm.trans ok.result)
  exact Values.Datum.text.inj (Objects.Value.primitive.inj val)

end JsProof.Test262.EvalForeign

import Test262SmClassEnvironmentsLoop

/-!
Both direct eval contexts create the class name environment before the computed method name is read. The immutable binding remains uninitialized. Both caller modes throw during evaluation, after parsing a complete Script with the exact class form.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassEnvironments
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

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

def computed (expr : Bool) (t : Tokens) : Option String := do
  let t ← if expr then take [.lp] t else some t
  let (x,t) ← beginClass t
  let t ← take [.lb,.word x,.rb,.lp,.rp,.lc,.rc] t
  let t ← take [.rc] ((take [.semi] t).getD t)
  let t ← if expr then take [.rp] t else some t
  let [] ← finish t | none
  pure x

def decode (expr : Bool) (source : Text) : Option String :=
  do computed expr (← SmStrictSyntax.tokens source)

def Parsed (expr : Bool) (source : Text) (x : String) :=
  ∃ t, SmStrictSyntax.Spelled source t ∧ SmStrictSyntax.tokens source = some t ∧
    computed expr t = some x

theorem decoded_iff {expr source x} : decode expr source = some x ↔ Parsed expr source x := by
  constructor
  · intro ok
    obtain ⟨t,scan,read⟩ := unpack ok
    exact ⟨t,SmStrictSyntax.spelled scan,scan,read⟩
  · rintro ⟨_,_,scan,read⟩;exact repack scan read

def pending (x : String) := ClassBindings.State.fresh {} (some x)

def abrupt (h : World) := EvalResult.Completion.thrown (.object h.nodes.length)

def atName (x : String) (h : World) : Option (EvalResult.Completion × World) :=
  match (pending x).get .inside x with
  | some .referenceError => some (abrupt h,next .reference h)
  | _ => none

def engine (expr : Bool) : EvalResult.Engine String World where
  parse input := (decode expr input).map fun x => .body false x
  eval direct _ x h :=
    if direct then atName x h else none

structure Early (expr : Bool) (source : Text) (h : World) : Prop where
  complete : ∃ x, Parsed expr source x ∧ (pending x).get .inside x = some .referenceError
  context : ∀ strict, EvalResult.Performs (engine expr) true ⟨strict,true⟩
    (.primitive (.text source)) h (abrupt h) (next .reference h)
  caught : Checked .reference h (next .reference h)

theorem early_iff {expr source h} (ready : Ready h) :
    (decode expr source).isSome = true ↔ Early expr source h := by
  constructor
  · intro valid
    cases parsed : decode expr source with
    | none => rw [parsed] at valid;cases valid
    | some x =>
      have failure : (pending x).get .inside x = some .referenceError :=
        (ClassBindings.temporal_dead_zone {} x .constructor).1
      refine ⟨⟨x,decoded_iff.mp parsed,failure⟩,?_,ready.checked _⟩
      intro strict
      have body : (engine expr).parse source = some (.body false x) := by
        change (decode expr source).map _ = _
        rw [parsed];rfl
      exact EvalResult.Performs.complete (text:=source) (c:=abrupt h) rfl rfl body
        (by change atName x h = _;rw [atName,failure])
  · intro early
    obtain ⟨x,sourceOk,_⟩ := early.complete
    rw [decoded_iff.mpr sourceOk];rfl

theorem closed (source : Text) (strict expr : Bool) (h : World) :
    EvalResult.perform (engine expr) false ⟨strict,true⟩ (.primitive (.text source)) h = none := rfl

end JsProof.Test262.SmClassEnvironments

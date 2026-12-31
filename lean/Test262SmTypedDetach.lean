import Test262SmTypedDetachInput

/-!
ECMA-262 16th edition §§23.2.3.32, 23.2.3.33 and 23.2.3.36. The approved omitted comparator passes the callable gate. Validation of the detached view stops before result allocation or index and value conversion. The host detaches the live buffer returned by the original receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedDetach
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
open TypedChangeInvalid (Method)

open SmTypedInput (Prepared prepare layout width)
open SmIntrinsicError (Checked initial next)

def input (p : Program) := p.items.map fun i => Values.Datum.number (.ofNat i)

def approved (p : Program) := (prepare .int32 (input p)).isSome

structure Runs (p : Program) : Prop where
  construct : ∃ ys, Prepared .int32 (input p) ys
  detach : TypedArraySetup.Detached (layout .int32 (input p)) (width .int32 (input p))
  stopped : TypedChangeInvalid.Fails p.op (layout .int32 (input p))
  caught : Checked .typeError HarnessSelf.initial (next .typeError HarnessSelf.initial)

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    unfold approved at ok
    cases hit : prepare .int32 (input p) with
    | none => rw [hit] at ok;cases ok
    | some ys => exact ⟨⟨ys,SmTypedInput.prepare_iff.mp hit⟩,TypedArraySetup.detach _ _,
        TypedChangeInvalid.fails _ _,initial.checked _⟩
  · intro ok
    obtain ⟨ys,b⟩ := ok.construct
    rw [approved,SmTypedInput.prepare_iff.mpr b]
    rfl

theorem live_then_invalid {p : Program} (ok : Runs p) :
    let l := layout .int32 (input p)
    let bytes := width .int32 (input p)
    let h := l.store (.live bytes)
    TypedArrays.validate h.slots h.load TypedArrayStates.target = .normal (l.record (.live bytes)) ∧
      h.node TypedArrayStates.targetId = (l.store .detached).node TypedArrayStates.targetId ∧
      TypedArrayBrands.call (l.store .detached) (.object p.op.entry.id)
        TypedArrayStates.target p.op.args = some (.fail .bounds) := by
  obtain ⟨_,setup⟩ := ok.construct
  obtain ⟨_,made⟩ := setup.writes true
  exact ⟨made.allocated.validated,ok.detach.sameView,ok.stopped.2.2⟩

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

end JsProof.Test262.SmTypedDetach

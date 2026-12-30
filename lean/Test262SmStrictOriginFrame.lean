import Test262SmStrictOriginDispatch
import Test262SmStrictReceiverMethod

/-!
The frame binds this once. The direct eval inherits this binding, writes eval_this and leaves call_this untouched. The suspended call then writes its own global. Strict mode keeps a primitive, while the other case supplies one fresh wrapper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictOrigin
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmStrictSyntax (Probe Request Row Shape Oracle analyze decoded_iff block)
open SmStrictLegacy (Sequence Admissible)
open EvalResult (Site)


open SmStrictReceiver (Store Target Frame initial via Dispatched)

-- The global var cells are disjoint from the suspended function's this binding.
structure Captures where
  self : V
  nested : V := .undef
  caller : V := .undef

def copied : Shape Bool := fun strict ts => do
  let [] ← finish (← take [.word "eval_this",.eq,.word "this"] ts) | none
  pure strict

def binding : EvalResult.Engine Unit Captures where
  parse s := do pure (.body (← analyze copied s) ())
  eval direct _ _ st := do
    guard direct
    pure (.normal st.self,{st with nested:=st.self})

theorem direct {p d} (ok : SmStrictSyntax.Decoded copied p d) (m : Bool) (a b y : V) :
    EvalResult.Performs binding true ⟨m,true⟩ (.primitive (.text p))
      ⟨y,a,b⟩ (.normal y) ⟨y,y,b⟩ := by
  have read : binding.parse p = some (.body d ()) := repack (decoded_iff.mpr ok) rfl
  exact .complete (text:=p) (c:=.normal y) rfl rfl read rfl

def function (m : Bool) : Target := if m then .strict else .lenient

def receiver (m : Bool) (p : Program) : Option (V × Store) := do
  let (y,h) ← via m initial (function m) (flag p.arg) false
  let (.normal _,s) ← EvalResult.perform binding true ⟨m,true⟩ (.primitive (.text p.script))
    {self:=y} | none
  let t := {s with caller:=s.self}
  guard (decide (t.caller = t.nested))
  pure (t.caller,h)

structure Preserved (m : Bool) (p : Program) (y : V) (h : Store) : Prop where
  enters : Dispatched m initial (function m) (flag p.arg) false y h
  decoded : ∃ own, SmStrictSyntax.Decoded copied p.script own
  writes : ∀ a b, EvalResult.Performs binding true ⟨m,true⟩ (.primitive (.text p.script))
    ⟨y,a,b⟩ (.normal y) ⟨y,y,b⟩
  strict : m = true → y = flag p.arg ∧ h = initial
  boxed : m = false → ∃ i o, y = .object i ∧
    Assign.wrapper SmStrictReceiver.proto (flag p.arg) = some o ∧
    initial.node i = none ∧ h.node i = some o

theorem receiver_iff {m p y h} :
    receiver m p = some (y,h) ↔ Preserved m p y h := by
  have same (v : V) : guard (decide (v = v) = true) = some () := by
    rw [decide_eq_true rfl]; rfl
  have run (v : V) (t : Store)
      (got : via m initial (function m) (flag p.arg) false = some (v,t))
      (hit : ∃ own, SmStrictSyntax.Decoded copied p.script own) :
      receiver m p = some (v,t) := by
    obtain ⟨_,hit⟩ := hit
    exact repack got (repack (EvalResult.perform_iff.mpr (direct hit m .undef .undef v))
      (repack (same v) rfl))
  constructor
  · intro ok
    obtain ⟨⟨v,t⟩,access,rest⟩ := unpack ok
    cases parse : analyze copied p.script with
    | none =>
      have bad : EvalResult.perform binding true ⟨m,true⟩ (.primitive (.text p.script))
          {self:=v} = none := by
        have aux : ∀ (e : EvalResult.Engine Unit Captures), e.parse p.script = none →
            EvalResult.perform e true ⟨m,true⟩ (.primitive (.text p.script))
              {self:=v} = none := by
          intro e no
          unfold EvalResult.perform
          dsimp only [EvalResult.asText]
          rw [no]; rfl
        apply aux
        change (analyze copied p.script >>= _) = none
        rw [parse]; rfl
      obtain ⟨_,hit,_⟩ := unpack rest
      rw [bad] at hit
      cases hit
    | some own =>
      have read := decoded_iff.mp parse
      cases Option.some.inj ((run v t access ⟨_,read⟩).symm.trans ok)
      have dispatch := SmStrictReceiver.dispatched access
      refine ⟨dispatch,⟨own,read⟩,fun a b => direct read m a b y,?_,?_⟩
      · rintro rfl
        exact Frame.exact dispatch.2.2
      · rintro rfl
        exact Frame.fresh dispatch.2.2 rfl
  · intro ok
    exact run y h (repack (show SmStrictReceiver.resolves initial (function m).id
      (key "call") (.object (function m).id) 23 = some () from by cases m <;> rfl)
      (SmStrictReceiver.recv_iff.mpr ok.enters.2.2)) ok.decoded

end JsProof.Test262.SmStrictOrigin

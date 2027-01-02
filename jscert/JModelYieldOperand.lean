import JModelYieldStart
import JModelPipeline
import Test262YieldOperand

/-!
The next method is checked at each resume. Value and done are read before inspecting the accessor count or the caught ReferenceError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.OperandClient
open Test262 YieldControl
open YieldOperand (Body Op World Seen State host make read generatorId nextFn observe initial Ran)
open GeneratorMeta (key)

def protocol : Protocol YieldOperand.Op World :=
  ⟨host,make,fun _ => generatorId,fun h => read h generatorId (key "next"),fun _ => nextFn⟩

def client (body : Body) : Client YieldOperand.Op World Seen where
  protocol := protocol
  send _ := .undef
  accepts item t i := decide (observe t.store i body = some item)

variable {body : Body} {s t : YieldOperand.State} {item : Seen} {items : List Seen}

theorem step :
    Full (client body) s (item :: items) t ↔
      ∃ i u, YieldOperand.Stepped s i u ∧ observe u.store i body = some item ∧
        Full (client body) u items t := by
  rw [Full,cons (client body).protocol.fits]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr decide_eq_true_iff Iff.rfl)

theorem run_iff : Full (client body) s items t ↔ Ran body s items t := by
  induction items generalizing s with
  | nil =>
    constructor
    · intro h
      obtain ⟨ok,rfl⟩ := closed_iff.mp h
      exact .closed ok
    · intro h
      cases h with
      | closed ok => exact closed_iff.mpr ⟨ok,rfl⟩
  | cons item xs ih =>
    rw [step]
    constructor
    · rintro ⟨i,u,ran,saw,more⟩; exact .next ran saw (ih.mp more)
    · intro h
      cases h with
      | next ran saw more => exact ⟨_,_,ran,saw,ih.mpr more⟩

def Executed (strict : Bool) (p : YieldOperand.Program) :=
  ∃ t, Trace (client p.body).protocol.methods (YieldControl.start (client p.body) (initial strict p.body) p.expected)
    ⟨.closed,YieldOperand.realm strict⟩ () t

theorem accepted {strict : Bool} {p : YieldOperand.Program} :
    Executed strict p ↔ YieldOperand.Passed strict p := by
  constructor
  · rintro ⟨_,run⟩
    obtain ⟨_,seed,done⟩ := start_iff.mp run
    exact ⟨_,_,seed,run_iff.mp done⟩
  · rintro ⟨_,_,seed,done⟩
    exact ⟨_,start_iff.mpr ⟨_,seed,run_iff.mpr done⟩⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {strict : Bool} {src : String} :
    YieldOperand.Pass strict src ↔ Accepted sys w YieldOperand.lexAll YieldOperand.parse strict src
      (Executed strict) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl accepted.symm)

theorem executes {mode : Bool} {n : Nat} {u : YieldOperand.State}
    (found : YieldOperand.execute mode body n = some (items,u)) :
    Trace (client body).protocol.methods (YieldControl.start (client body) (initial mode body) items)
      ⟨.closed,YieldOperand.realm mode⟩ () u := by
  obtain ⟨a,init,run⟩ := GeneratorMeta.unpack found
  exact start_iff.mpr ⟨a,init,run_iff.mpr (YieldOperand.ran run)⟩

theorem shadow (x y : Values.Datum) :
    Executed false ⟨.withScope x y,YieldOperand.outline x y⟩ ∧
    ¬ Executed true ⟨.withScope x y,YieldOperand.outline x y⟩ := by
  obtain ⟨ok,blocked⟩ := YieldOperand.around_with x y
  constructor
  · cases h : YieldOperand.execute false (.withScope x y) 4 with
    | none => rw [h] at ok; cases ok
    | some pair =>
      obtain ⟨xs,u⟩ := pair
      rw [h] at ok
      cases ok
      exact ⟨u,executes h⟩
  · intro bad
    obtain ⟨_,_,init,_⟩ := accepted.mp bad
    cases (blocked.symm.trans init)

theorem untouched (strict : Bool) :
    ∃ u, Trace (client .getter).protocol.methods
      (YieldControl.start (client .getter) (initial strict .getter)
        [⟨.object YieldOperand.spy,GeneratorMeta.flag false,.count (GeneratorMeta.num 0)⟩,
         ⟨.undef,GeneratorMeta.flag true,.count (GeneratorMeta.num 0)⟩])
      ⟨.closed,YieldOperand.realm strict⟩ () u ∧ u.store.extra.count = 0 := by
  obtain ⟨u,ok,count⟩ := YieldOperand.no_get_iterator strict
  exact ⟨u,executes ok,count⟩

end JsProof.JSCert.Registered.OperandClient

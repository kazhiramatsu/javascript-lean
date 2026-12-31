import Test262TemporalRelativeCalendarSetup

/-!
Evaluate calendar candidates as values. Besides scalars, the grammar constructs symbols and ordinary records, or looks up a constructor or its prototype. None carries any initialized calendar slot. Preserve the stronger getter and missing-field evidence for relative date conversion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeCalendar
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site)
open TemporalTypes (Part Fault TypeErrorInfo Global)
open TemporalRelativeReject (Action Method Operands)
open TemporalRelativeShape (Installed Bound Call)
open TemporalWrong (Library Blank Prototype Make Sample Row)
open GeneratorMeta (V key ascii)
open Like (Target)
variable {S : Type} {w t v z : World S} {i j k fn g : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {a : Action} {strict : Bool} {x : V}

inductive Other (w : World S) : V → Prop where
  | primitive {d} : TemporalCalendar.kind d = true → Other w (.primitive d)
  | symbol {n} : Other w (.symbol n)
  | bare {id} : Blank w id → Other w (.object id)
  | getter {id getter target} : (target = Target.date ∨ target = .zonedDateTime) →
      Prototype w target id getter → Other w (.object id)

theorem Other.later (h : Other w x) (ext : w.extendsHeap z) : Other z x := by
  cases h with
  | primitive ok => exact .primitive ok
  | symbol => exact .symbol
  | bare b => exact .bare (b.later ext)
  | getter ok proto => exact .getter ok (proto.later ext)

theorem Other.wrong (h : Other w x) : TemporalCalendar.Wrong w x := by
  cases h with
  | primitive ok => exact .primitive ok
  | symbol => exact .symbol
  | bare b =>
    obtain ⟨_,node⟩ := b.node
    exact .missing node b.slot
  | getter _ proto =>
    obtain ⟨_,node,_⟩ := proto.getter
    exact .missing node proto.slot

def supported : Sample → Bool
  | .symbol | .empty => true
  | .scalar d => TemporalCalendar.kind d
  | .constructorOf f | .prototypeOf f => decide (f = .date ∨ f = .zonedDateTime)

theorem make {s : Sample} (h : Scope r e fn a w) (good : supported s = true) :
    ∃ x z, Make r w s x z ∧ Other z x ∧ w.extendsHeap z := by
  cases s with
  | scalar d => exact ⟨_,_,.scalar,.primitive good,World.unchanged _⟩
  | symbol =>
    refine ⟨_,_,.symbol,.symbol,?_⟩
    exact ⟨rfl,fun _ _ n => ⟨n,rfl⟩⟩
  | empty =>
    obtain ⟨_,_,made,obj,more⟩ := TemporalTypes.made r w []
    exact ⟨_,_,.empty made,.bare (TemporalWrong.empty obj (h.initial.home.keep more).fields),more⟩
  | constructorOf f =>
    rw [supported,decide_eq_true_eq] at good
    rcases good with rfl | rfl
    · obtain ⟨_,_,lib⟩ := h.plain
      exact ⟨_,_,.constructorOf lib.binding lib.callable.1,.bare lib.function,World.unchanged _⟩
    · obtain ⟨_,_,lib⟩ := h.zoned
      exact ⟨_,_,.constructorOf lib.binding lib.callable.1,.bare lib.function,World.unchanged _⟩
  | prototypeOf f =>
    rw [supported,decide_eq_true_eq] at good
    rcases good with rfl | rfl
    · obtain ⟨_,_,lib⟩ := h.plain
      exact ⟨_,_,.prototypeOf lib.binding lib.path,.getter (.inl rfl) lib.prototype,World.unchanged _⟩
    · obtain ⟨_,_,lib⟩ := h.zoned
      exact ⟨_,_,.prototypeOf lib.binding lib.path,.getter (.inr rfl) lib.prototype,World.unchanged _⟩

end JsProof.Test262.TemporalRelativeCalendar

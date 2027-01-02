import FlowKeyedValidScript

/-!
For each exact piece, the original scope transition and its Flow
implementation agree after interpreting slots. The program computes
its own state. The reverse proof recovers the original slot from a
successful initializer, including the power choice.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedValidComposition
open Values Objects Flow.Linear
open Keyed (Table Registered)
open Keyed.RoundTrip (Action)
open KeyedGate (Trace)
variable {reg : Registered} {id : ObjectId} {kind : Keyed.Kind}
  {xs ys : Table} {q : Action} {qs more : List Action}
open KeyedValid
open KeyedValid.Segments (Test Observes Item)
open KeyedValid.Compact (Piece)
open GeneratorMeta (V)
variable {test : Segments.Test} {v : V} {choose : Choices} {g : KeyedValid.Scope} {seen : Bool}
  {pieces tail : List Piece} {parts : List String} {strict : Bool}


open GeneratorMeta (unpack guarded repack)

theorem compatible_back {big : Bool} {slot : Slot}
    (ok : Compatible big (slot.value choose)) : slot.compatible big = true := by
  cases slot with
  | known => exact admits_iff.mpr ok
  | numeric => cases big <;> first | rfl | cases ok

theorem prepare_back {e : KeyedValid.Init} (ok : Initialized choose g e v) :
    ∃ slot, prepare g e = some slot ∧ slot.value choose = v := by
  cases ok with
  | data | symbol | alloc => exact ⟨.known _,rfl,rfl⟩
  | power => exact ⟨.numeric _,rfl,rfl⟩
  | bigInt lit => exact ⟨.known _,repack (BigIntText.parse_iff.mpr lit) rfl,rfl⟩
  | typed first second a b =>
    rw [prepare,first,second]
    dsimp only [Bind.bind,Option.bind]
    rw [compatible_back a,compatible_back b]
    exact ⟨.known _,rfl,rfl⟩

variable {p : Probe} {item : Item} {t : State}

theorem command_iff (good : p.Good) :
    Trace (command choose p item) (values choose g,seen) () t ↔
      ∃ u next, Segments.next g seen item = some (u,next) ∧ t = (values choose u,next) := by
  cases item with
  | gap =>
    constructor
    · intro ok;exact ⟨g,seen,rfl,(KeyedSchedule.finish.mp ok).2.symm⟩
    · rintro ⟨_,_,eq,rfl⟩;cases eq;exact KeyedSchedule.finish.mpr ⟨rfl,rfl⟩
  | decl d =>
    rw [declaration]
    constructor
    · rintro ⟨rfl,free,no,v,made,rfl⟩
      obtain ⟨slot,picked,rfl⟩ := prepare_back made
      refine ⟨(d.name,slot)::g,false,?_,rfl⟩
      have valid : novel g d.name = true := by rw [novel,free,no];rfl
      have bound : extend g d = some ((d.name,slot)::g) := by rw [extend,valid,picked];rfl
      rw [Segments.next,bound];rfl
    · rintro ⟨_,_,eq,rfl⟩
      obtain ⟨_,first,more⟩ := unpack eq
      obtain ⟨_,init,done⟩ := unpack more
      obtain ⟨_,fresh,more⟩ := unpack init
      obtain ⟨_,made,eq⟩ := unpack more
      cases eq;cases done
      obtain ⟨free,missing⟩ := Bool.and_eq_true_iff.mp (guarded fresh)
      exact ⟨of_decide_eq_true (guarded first),free,Option.isNone_iff_eq_none.mp missing,
        _,prepare_sound made choose,rfl⟩
  | test b =>
    rw [run_test]
    constructor
    · rintro ⟨slot,hit,_,rfl⟩
      exact ⟨g,true,repack hit rfl,rfl⟩
    · rintro ⟨_,_,eq,rfl⟩
      obtain ⟨slot,found,done⟩ := unpack eq
      cases done
      exact ⟨slot,found,trial_complete good (Segments.observes _ b),rfl⟩

theorem check_iff (choose : Choices) (good : p.Good) :
    Segments.check g seen (pieces.map Piece.item) = true ↔
    ∃ env, Trace (scriptPlan choose p pieces) (values choose g,seen) () (env,true) := by
  induction pieces generalizing g seen with
  | nil =>
    constructor
    · intro eq;change seen = true at eq;cases eq;exact ⟨_,KeyedSchedule.finish.mpr ⟨rfl,rfl⟩⟩
    · rintro ⟨_,done⟩;exact (Prod.mk.inj (KeyedSchedule.finish.mp done).2).2
  | cons piece tail ih =>
    rw [List.map_cons,Segments.check]
    constructor
    · intro valid
      cases hit : Segments.next g seen piece.item with
      | none => rw [hit] at valid;cases valid
      | some pair =>
        obtain ⟨t,b⟩ := pair
        rw [hit] at valid
        obtain ⟨env,ran⟩ := (ih (g := t) (seen := b)).mp valid
        exact ⟨env,cons.mpr ⟨_,(command_iff good).mpr ⟨_,_,hit,rfl⟩,ran⟩⟩
    · rintro ⟨env,did⟩
      obtain ⟨_,start,rest⟩ := cons.mp did
      obtain ⟨_,_,eq,rfl⟩ := (command_iff good).mp start
      rw [eq]
      exact ih.mpr ⟨_,rest⟩

end JsProof.Test262.KeyedValidComposition

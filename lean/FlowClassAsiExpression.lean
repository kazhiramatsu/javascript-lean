import FlowClassOrdinaryRead
import FlowClassProcess
import Test262ClassAsi

/-! Interpret expression continuations only after the line-sensitive
    reader has parsed a field. Membership performs a prototype search,
    indexed access performs a Get, and writes use strict PutValue. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassAsi.AsiFlow
open Values (Text)
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open ClassProcess.ProcessFlow (Parts Matches)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Objects.ClassDefinition (Field Pending Captured Filled Interrupted)
open Flow.Linear.Commands (receipt)
open Flow.Linear (isolate isolate_eq)

abbrev Answer := Objects.Completion V

def membership (name : String) : Code Answer :=
  .read fun h =>
  fetch (ObjectBox.lookup h name) fun left =>
  fetch (ClassDefault.objectId h "z") fun right =>
  (Flow.FieldSchedule.key plain left).bind fun
    | .normal k =>
      .read fun t =>
      (Flow.OrdinaryAccess.lookup right k t.nodes.length).bind fun found =>
        .done (.normal (flag found.isSome))
    | _ => .blocked "abrupt membership key"

theorem membership_effect (name h) :
    effect (membership name) h = member h name := by
  rw [membership,effect,member]
  cases ObjectBox.lookup h name with
  | none => rfl
  | some left =>
    cases ClassDefault.objectId h "z" with
    | none => rfl
    | some right =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,effect_of_implements (Flow.FieldSchedule.key_iff plain _)]
      cases Objects.Compound.Property.key plain h left with
      | none => rfl
      | some pair =>
        rcases pair with ⟨_|_|_,t⟩
        case normal k =>
          dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
          rw [sequence,effect_of_implements (Flow.OrdinaryAccess.lookup_iff ..)]
          cases search t right k t.nodes.length <;> rfl
        all_goals rfl

def select (s : Text) (n : Nat) : Code Answer :=
  (Flow.OrdinaryReference.read plain noCalls (Flow.FieldSchedule.key plain)
    (.primitive (.text s),num n)).bind fun
    | .normal (_,v) => .done (.normal v)
    | _ => .blocked "abrupt indexed access"

theorem select_effect (s n h) :
    effect (select s n) h = indexed h s n := by
  rw [select,sequence,effect_of_implements
    (Flow.OrdinaryReference.read_iff no_calls (Flow.FieldSchedule.key_iff plain) _),indexed]
  cases Objects.Compound.Property.read plain h (.primitive (.text s),num n) with
  | none => rfl
  | some pair => rcases pair with ⟨⟨_,_⟩|_|_,_⟩ <;> rfl

def store (id : ObjectId) (k : Text) (v : V) : Code Answer :=
  Flow.OrdinaryReference.set plain noCalls true
    (.done (.normal (.object id))) (.done (.normal (.primitive (.text k)))) (.done (.normal v))

theorem store_iff (id k v) :
    Flow.Effect.Implements machine (store id k v) (Objects.Assignment.run (write id k v)) :=
  Flow.OrdinaryReference.set_iff (base := constant (.object id))
    (index := constant (.primitive (.text k))) (rhs := constant v)
    no_calls (Flow.Effect.Implements.done _) (Flow.Effect.Implements.done _)
      (Flow.Effect.Implements.done _) true

def expression : Expression → Code Answer
  | .value v => .done (.normal v)
  | .slot x => .read fun h => fetch (ObjectBox.lookup h x) fun v => .done (.normal v)
  | .write k v => .read fun h => fetch (ClassDefault.objectId h "obj") fun id => store id k v
  | .indexed s n => select s n
  | .member x => membership x

theorem expression_effect (e h) :
    effect (expression e) h = ClassAsi.eval h e := by
  cases e with
  | value => rfl
  | slot x => rw [expression,effect,ClassAsi.eval]; cases ObjectBox.lookup h x <;> rfl
  | write k v =>
    rw [expression,effect,ClassAsi.eval]
    cases ClassDefault.objectId h "obj" with
    | none => rfl
    | some id => exact effect_of_implements (store_iff id k v) h
  | indexed s n => exact select_effect s n h
  | member x => exact membership_effect x h

def parts : Parts Expression := ⟨expression,Flow.FieldSchedule.key plain,fun _ => expression⟩

theorem matches_runner : Matches parts runner := by
  have step : Flow.FieldSchedule.Computes machine expression ClassAsi.eval := by
    intro e h a t
    rw [Flow.Linear.runs_iff,expression_effect]
  exact ⟨step,Flow.FieldSchedule.key_iff plain,fun _ => step⟩

end JsProof.Test262.ClassAsi.AsiFlow

import FlowClassSearchNumber

/-! Source values in evaluation order. Each hole records the absence
    of an own element, distinct from evaluating the literal undefined. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SearchScripts.SearchFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Commands (receipt)
open Objects.ArraySearch (Request Offset truncate)

def allocate (o : Object) : Code V := emit (fun h => ArrayScripts.allocate h o)

def literalArray (slots : Arrays.Slots) : Code V :=
  fetch (Arrays.literal (some ArrayScripts.arrayProto) slots) allocate

theorem literal_effect (slots h) : effect (literalArray slots) h = literal h slots := by
  unfold literalArray literal
  apply Reads.visit
  intro o
  rfl

def term : Term → Code V
  | .scalar s => fetch s.eval fun d => .done (.primitive d)
  | .name id => .read fun h => fetch (ArrayScripts.lookup h id) .done
  | .builtin b => .done (.object b.id)
  | .box s => fetch s.eval fun d => (wrapped (.primitive d)).bind fun
      | .normal i => .done (.object i)
      | _ => .blocked "primitive box failed"
  | .symbol _ => emit fun h => let (i,t) := h.allocate {}; (.symbol i,t)
  | .emptyObject => emit (fun h => fresh h plain)
  | .emptyArray => literalArray []

theorem term_effect (a h) : effect (term a) h = a.eval h := by
  cases a with
  | scalar s => rw [term,Term.eval]; cases s.eval <;> rfl
  | name id => rw [term,Term.eval,effect]; cases ArrayScripts.lookup h id <;> rfl
  | box s =>
    rw [term,Term.eval]
    apply Reads.visit
    intro d
    apply receiving (wrapped_effect _ _)
    intro result u
    cases result <;> rfl
  | emptyArray => exact literal_effect [] h
  | builtin | symbol | emptyObject => rfl

theorem list_effect {A : Type} {step : A → Code V} {ev : Realm → A → Option (V × Realm)}
    (one : ∀ a h, effect (step a) h = ev h a) (items h) :
    effect (Flow.Events.compile step items) h = evalList ev h items :=
  Flow.Linear.Gate.collected one (fun _ => rfl) (fun _ _ _ => rfl) items h

def slot : Option Term → Code (Option V)
  | none => .done none
  | some a => (term a).bind fun v => .done (some v)

theorem slots_effect (items h) :
    effect (Flow.Events.compile slot items) h = elements h items := by
  induction items generalizing h with
  | nil => rfl
  | cons a rest ih =>
    rw [Flow.Events.compile]
    cases a with
    | none =>
      rw [slot,elements,sequence]
      dsimp only [effect,Option.bind_eq_bind,Option.bind_some]
      apply receiving (ih h)
      intros
      rfl
    | some t =>
      rw [slot,elements,sequence,sequence,term_effect]
      cases t.eval h with
      | none => rfl
      | some pair =>
        obtain ⟨_,s⟩ := pair
        dsimp only [effect,Option.bind_eq_bind,Option.bind_some]
        apply receiving (ih s)
        intros
        rfl

end JsProof.Test262.SearchScripts.SearchFlow

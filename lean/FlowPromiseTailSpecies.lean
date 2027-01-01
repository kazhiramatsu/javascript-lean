import FlowLinearQuery
import FlowClassOrdinaryGet
import FlowClassLinearFallback
import Test262PromiseTailSpecies

/-! Read the constructor on the example instance, then @@species on the
constructor. A subclass logs receiver 5 even though its getter returns
constructor 3. Only successful selection contributes a visit. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseTailComposition
open PromiseTail
open Objects (ObjectId Key)
open PromiseMethod (Pair Job)
open Async (Outcome)
open AsyncPromiseFinally (Constructor Cause)
open Flow.Linear
open Flow.Linear.Query (eval)
abbrev Task := Flow.Linear.Code State

def fire : Flow.OrdinaryAccess.Dispatcher (List ObjectId) Empty Empty :=
  fun fn receiver _ => match receiver with
    | .object id => .read fun h => .write {h with extra := h.extra ++ [id]} <|
        .done (if fn == 7 then .normal receiver
          else if fn == 8 then .normal (.object 3) else .typeError)
    | _ => .done .typeError

theorem dispatches : Flow.OrdinaryAccess.Dispatches machine fire readSpecies := by
  intro fn v args h result t
  rw [runs_iff]
  cases v with
  | object id =>
    dsimp only [fire,readSpecies]
    cases (fn == 7) <;> cases (fn == 8) <;> rfl
  | _ => rfl

def read (id : ObjectId) (k : Key) : Query.Op (Objects.Outcome (List ObjectId) Objects.Value) :=
  isolate ⟨layout,[]⟩ (Flow.OrdinaryAccess.get fire id k (.object id) 4)

theorem read_eq (id : ObjectId) (k : Key) :
    eval (read id k) = Objects.get readSpecies ⟨layout,[]⟩ id k (.object id) 4 := by
  rw [read,Query.run]
  exact effect_of_implements (Flow.OrdinaryAccess.get_iff dispatches id k (.object id) 4) _

def constructor (family : Constructor) : Query.Op ObjectId :=
  fetch (exampleNode family) fun id => (read id PromiseLift.ctorKey).bind fun
    | (.normal (.object c),_) => .done c
    | _ => .blocked "missing constructor"

theorem constructor_eq (family : Constructor) :
    eval (constructor family) = owner family := by
  rw [constructor,Query.lookup,owner]
  cases exampleNode family with
  | none => rfl
  | some id =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Query.bind,read_eq]
    rcases Objects.get readSpecies ⟨layout,[]⟩ id PromiseLift.ctorKey (.object id) 4 with _|⟨r,t⟩
    · rfl
    cases r with
    | normal v => cases v <;> rfl
    | _ => rfl

def select (family : Constructor) : Query.Op (ObjectId × Constructor) :=
  (constructor family).bind fun id => (read id PromiseLift.speciesKey).bind fun
    | (.normal result,t) =>
      match t.extra with
      | [receiver] => fetch (asFamily result) fun c => .done (receiver,c)
      | _ => .blocked "expected one getter"
    | _ => .blocked "species access failed"

theorem select_eq (family : Constructor) : eval (select family) = species family := by
  rw [select,Query.bind,constructor_eq,species]
  cases owner family with
  | none => rfl
  | some id =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Query.bind,read_eq]
    rcases Objects.get readSpecies ⟨layout,[]⟩ id PromiseLift.speciesKey (.object id) 4 with _|⟨r,t⟩
    · rfl
    cases r with
    | normal v =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rcases t.extra with _|⟨_,_|_⟩
      · rfl
      · cases asFamily v <;> rfl
      · rfl
    | _ => rfl

def choose (id : Nat) : Task Constructor :=
  .read fun s => fetch (s.core.constructorOf id) fun family =>
    (isolate () (select family)).bind fun p =>
      .write {s with visits := s.visits ++ [⟨id,p.1.1,p.1.2⟩]} (.done p.1.2)

theorem choose_eq (id : Nat) (s : State) : effect (choose id) s = lookupSpecies s id := by
  rw [choose,effect,Flow.Linear.lookup,lookupSpecies]
  cases s.core.constructorOf id with
  | none => rfl
  | some f =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [sequence,isolate_eq,Query.result,select_eq]
    cases species f <;> rfl

end JsProof.Test262.PromiseTailComposition

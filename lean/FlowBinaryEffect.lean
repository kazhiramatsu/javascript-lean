import FlowObjectEffect
import Test262Binary

/-!
The operator profiles keep the exact world of each result, including
allocation, local bindings and observable calls. Reuse the Flow error
continuation for all four faults. An unsupported operation is blocked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryComposition
open Values Objects BinaryScript
open GeneratorMeta (V key str flag num)
open Objects.Compound (Binary)
open Flow.Effect (Implements)

abbrev Code := Flow.Plan World Empty Unit
abbrev Runtime := Flow.System World Empty Unit
abbrev Reply := Except Fault V
abbrev Term := Code Reply
abbrev Effect := World → Step
abbrev expansion : Flow.Expansion World Empty Unit := Empty.elim
abbrev isolated : Runtime := Flow.plain expansion

variable {sys : Runtime} {h t u : World} {strict : Bool} {r : Reply}
  {v x y : V} {fault : Fault} {e left right : BinaryScript.Expr}
variable {q : Term} {f : Effect} {k : V → Term} {g : V → Effect}

def value (v : V) : Term := .done (.ok v)
def raise (e : Fault) : Term := .done (.error e)
def atom (f : Effect) : Term := .action f "unsupported operator step"
def next (part : Term) (k : V → Term) : Term := Flow.Effect.onSuccess part k

theorem value_matches (v : V) : Implements sys (value v) (fun h => done h v) :=
  Implements.done _

theorem raise_matches (e : Fault) : Implements sys (raise e) (fun h => fail h e) :=
  Implements.done _

theorem atom_matches (f : Effect) : Implements sys (atom f) f :=
  Implements.action _ _

theorem next_matches (first : Implements sys q f) (rest : ∀ v, Implements sys (k v) (g v)) :
    Implements sys (next q k) (fun h => forward (f h) g) :=
  by
    intro s result u
    rw [next,first.success rest,Flow.Effect.andThen]
    dsimp only
    cases f s with
    | none => rfl
    | some pair => rcases pair with ⟨_|_,_⟩ <;> rfl

theorem next_iff :
    Flow.Runs sys (next q k) h r t ↔
      (∃ e, Flow.Runs sys q h (.error e) t ∧ r = .error e) ∨
        ∃ x u, Flow.Runs sys q h (.ok x) u ∧ Flow.Runs sys (k x) u r t := by
  rw [next,Flow.Effect.onSuccess,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨result,_,first,tail⟩
    cases result with
    | error e => cases tail; exact .inl ⟨e,first,rfl⟩
    | ok x => exact .inr ⟨x,_,first,tail⟩
  · rintro (⟨_,first,rfl⟩|⟨_,_,first,tail⟩)
    · exact ⟨_,_,first,.done⟩
    · exact ⟨_,_,first,tail⟩

def update (write : World → Option World) (q : Term) : Term :=
  .read fun h => match write h with
    | none => .blocked "unsupported binding or property update"
    | some t => .write t q

theorem update_matches (write : World → Option World) (rest : Implements sys q f) :
    Implements sys (update write q) (fun h => (write h).bind f) := by
  intro s result t
  rw [update,Flow.Runs.read_iff]
  dsimp only
  cases write s with
  | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
  | some u => exact Flow.Runs.write_iff.trans rest

abbrev ObjectStep (A : Type) := Flow.ObjectEffect.Code State Empty Unit A

def fromObject (step : ObjectStep V) : Term :=
  step.bind fun
    | .normal x => value x
    | .typeError => raise .typeError
    | .throwValue x => raise (.thrown x)

theorem object_matches {p : ObjectStep V} {run : World → BinaryScript.Run}
    (ok : Implements sys p run) :
    Implements sys (fromObject p) (fun h => BinaryScript.lift (run h)) := by
  intro s result t
  rw [fromObject,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨out,u,first,last⟩
    dsimp only
    rw [ok.mp first]
    cases out <;> cases last <;> rfl
  · dsimp only
    cases step : run s with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨out,u⟩ := pair
      cases out <;> intro eq <;> cases eq <;> exact ⟨_,_,ok.mpr step,.done⟩

end JsProof.Test262.BinaryComposition

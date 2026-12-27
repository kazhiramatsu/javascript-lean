import Test262AsyncEvalParamsConflict

/-!
The initial global slot can be absent or hold any inert data value, including an object identity or a symbol. It is separate from the caller variable environment. A declaration records an assignment only when the initializer of the declaration is reached.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncEvalParams
abbrev Global := Option Objects.Value

def property (g : Global) := g.getD .undef

def same : Objects.Value → Objects.Value → Bool
  | .primitive a,.primitive b => Harness.same a b
  | a,b => decide (a = b)

theorem same_iff (x y : Objects.Value) : same x y = true ↔ x = y := by
  cases x <;> cases y <;> simp only [same,Harness.same_iff,decide_eq_true_eq,Objects.Value.primitive.injEq]

theorem unchanged (g : Global) : same (property g) (property g) = true :=
  (same_iff ..).mpr rfl

inductive Event where
  | capability
  | parameters (arguments : Slot)
  | directEval (name : Inner.Name)
  | introduced (name : Inner.Name)
  | assigned (name : Inner.Name) (value : Text)
  | syntaxError
  | startBody
  | createIterator
  | settle (rejected : Bool)
  deriving Repr, DecidableEq

structure Store where
  global : Global
  events : List Event := []
  locals : List (Inner.Name × Option Text) := []
  deriving Repr, DecidableEq

def Store.note (s : Store) (event : Event) := {s with events := s.events ++ [event]}

def Store.declare (s : Store) (decl : Inner.Declaration) : Store :=
  let t := s.note (.introduced decl.name)
  let u := match decl.initial with
    | none => t
    | some v => t.note (.assigned decl.name v)
  {u with locals := (decl.name,decl.initial) :: u.locals}

theorem declare_local (s : Store) (decl : Inner.Declaration) :
    (s.declare decl).global = s.global ∧
    (s.declare decl).locals = (decl.name,decl.initial) :: s.locals := by
  cases decl with
  | mk _ init => cases init <;> exact ⟨rfl,rfl⟩

def Function.begin (f : Function) (old : Global) (n : Inner.Name) : Store :=
  let start : Store := ⟨old,if f.generator then [] else [.capability],[]⟩
  (start.note (.parameters f.position.origin)).note (.directEval n)

def Function.eventsBefore (f : Function) (n : Inner.Name) : List Event :=
  (if f.generator then [] else [Event.capability]) ++
    [.parameters f.position.origin,.directEval n]

theorem begin_events (f : Function) (old : Global) (n : Inner.Name) :
    (f.begin old n).events = f.eventsBefore n := by
  rcases f with ⟨_,gen,_,_,_⟩
  cases gen <;> rfl

end JsProof.Test262.AsyncEvalParams

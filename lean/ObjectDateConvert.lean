import ObjectDateEdit

/-!
Convert only the supplied positions consumed by the setter. A missing
first argument is undefined. Carry each conversion's effects into the next
and stop at the first abrupt completion. The original receiver's slot
is captured separately from the current world.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Dates

abbrev Coerce (S : Type) := Value → World S → Step S Epoch

variable {S : Type}

def prepend (n : Epoch) : Step S (List Epoch) → Step S (List Epoch)
  | some (c,t) => some (c.map (n::·),t)
  | none => none

def convert (f : Coerce S) : List Value → World S → Step S (List Epoch)
  | [],w => some (.normal [],w)
  | v::vs,w =>
    match f v w with
    | some (.normal n,t) => prepend n (convert f vs t)
    | some (.throwValue e,t) => some (.throwValue e,t)
    | some (.typeError,t) => some (.typeError,t)
    | none => none

inductive Converts (f : Coerce S) :
    List Value → World S → Completion (List Epoch) → World S → Prop where
  | done : Converts f [] w (.normal []) w
  | abrupt : f v w = some (.throwValue e,t) → Converts f (v::vs) w (.throwValue e) t
  | error : f v w = some (.typeError,t) → Converts f (v::vs) w .typeError t
  | more : f v w = some (.normal n,t) → Converts f vs t c u →
      Converts f (v::vs) w (c.map (n::·)) u

variable {w t : World S} {f : Coerce S} {args : List Value} {c : Completion (List Epoch)}

theorem converted (ok : convert f args w = some (c,t)) : Converts f args w c t := by
  induction args generalizing w c t with
  | nil => cases ok; exact .done
  | cons v vs ih =>
    cases one : f v w with
    | none => rw [convert,one] at ok; cases ok
    | some pair =>
      obtain ⟨a,u⟩ := pair
      rw [convert,one] at ok
      cases a with
      | throwValue e => cases ok; exact .abrupt one
      | typeError => cases ok; exact .error one
      | normal n =>
        change prepend n (convert f vs u) = _ at ok
        cases rest : convert f vs u with
        | none => rw [rest] at ok; cases ok
        | some pair =>
          obtain ⟨r,z⟩ := pair
          rw [rest] at ok
          cases ok
          exact .more one (ih rest)

theorem Converts.eval (proof : Converts f args w c t) : convert f args w = some (c,t) := by
  induction proof with
  | done => rfl
  | abrupt e | error e => rw [convert,e]
  | more e _ ih => rw [convert,e]; exact congrArg (prepend _) ih

theorem Converts.unique {c' t'} (x : Converts f args w c t) (y : Converts f args w c' t') :
    c = c' ∧ t = t' :=
  Prod.mk.inj (Option.some.inj (x.eval.symm.trans y.eval))

def Method.arity : Method → Nat
  | .setTime => 1
  | .set _ field => field.arity
  | _ => 0

def supplied (m : Method) (args : List Value) :=
  (if args.isEmpty then [Value.undef] else args).take m.arity

def finish (m : Method) (i : ObjectId) (epoch : Epoch) :
    Step S (List Epoch) → Step S Epoch
  | some (.normal ns,w) =>
    (edit m epoch ns).map fun a => (.normal a.result,a.after w i)
  | some (.typeError,w) => some (.typeError,w)
  | some (.throwValue v,w) => some (.throwValue v,w)
  | none => none

def setter (m : Method) (f : Coerce S) : Body S Epoch :=
  fun i epoch vs w =>
    if m.arity = 0 then none else finish m i epoch (convert f (supplied m vs) w)

end JsProof.Objects.Dates

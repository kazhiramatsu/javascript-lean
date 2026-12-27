import Test262ForOfScopeCell

/-!
A closure retains its iteration binding in every later extension.
All captured values and addresses are characterized for an arbitrary
finite list, including repeated values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Lexical
def localize (immutable : Bool) (x : Atom) : Local := ⟨x,immutable⟩

theorem at_split (old later : List Local) (x : Local) :
    findLocal (old ++ x::later) old.length = some x := by
  induction old with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem preserved {f : Closure} {h : Memory} {v}
    (held : f.invoke h = some (.normal v)) (immutable : Bool) (x : Atom) :
    f.invoke (h.bind immutable x) = some (.normal v) := by
  have lookup : ∀ a val, h.lookup a = some val → (h.bind immutable x).lookup a = some val := by
    intro a val ok
    cases a with
    | outer | head => exact ok
    | iteration i =>
      have keep : ∀ xs i t, findLocal xs i = some t →
          findLocal (xs ++ [⟨x,immutable⟩]) i = some t := by
        intro xs
        induction xs with
        | nil => intro i t impossible; cases impossible
        | cons y ys ih =>
          intro i t found
          cases i with
          | zero => exact found
          | succ i => exact ih i t found
      rw [Memory.lookup] at ok
      cases found : findLocal h.locals i with
      | none => rw [found] at ok; cases ok
      | some t =>
        rw [Memory.bind,Memory.lookup,keep _ _ _ found]
        rw [found] at ok
        exact ok
  obtain ⟨env,b⟩ := f
  cases b <;> unfold Closure.invoke at *
  all_goals
    dsimp only at *
    try unfold typeStatement at *
    unfold load at *
    cases site : AsyncNamedScope.get (none::env) with
    | none => rw [site] at held; exact held
    | some a =>
      rw [site] at held
      dsimp only at held ⊢
      cases target : h.lookup a with
      | none => rw [target] at held; cases held
      | some t => rw [lookup _ _ target]; rw [target] at held; exact held

theorem sees_own (h : Memory) (old : Environment) (immutable : Bool)
    (x : Atom) (later : List Local) (other : Slot) :
    Closure.invoke ⟨h.fresh old immutable,.returning⟩ ⟨other,h.locals ++ ⟨x,immutable⟩::later⟩ =
      some (.normal x) := by
  change (Option.bind ((findLocal _ h.locals.length).map _) _) = _
  rw [at_split]
  rfl

/-- Binding initialization occurs before the closure is created.
The parent is the outside environment, never the temporary TDZ. -/
def collect (old : Environment) (immutable : Bool) :
    Memory → List Atom → Memory × List Closure
  | h,[] => (h,[])
  | h,x::xs =>
    let env := h.fresh old immutable
    let rest := collect old immutable (h.bind immutable x) xs
    (rest.1,⟨env,.returning⟩ :: rest.2)

theorem frames (old immutable h xs) :
    (collect old immutable h xs).1 =
      ⟨h.outside,h.locals ++ xs.map (localize immutable)⟩ := by
  induction xs generalizing h with
  | nil => rw [collect,List.map_nil,List.append_nil]
  | cons x xs ih =>
    rw [collect]
    dsimp only
    rw [ih,Memory.bind]
    dsimp only
    rw [List.append_assoc,List.map_cons]
    rfl

def invokeList (h : Memory) (fs : List Closure) :=
  fs.map fun f => f.invoke h

def answers (xs : List Atom) := xs.map fun x => some (Answer.normal x)

theorem captured (old immutable h xs) :
    invokeList (collect old immutable h xs).1 (collect old immutable h xs).2 =
      answers xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    rw [frames,collect]
    dsimp only [invokeList,answers]
    rw [List.map_cons (f := localize immutable),List.map_cons,List.map_cons]
    change Closure.invoke ⟨h.fresh old immutable,.returning⟩ ⟨h.outside,h.locals ++ ⟨x,immutable⟩::xs.map (localize immutable)⟩ :: _ = _
    rw [sees_own]
    have tail := ih (h.bind immutable x)
    rw [frames,Memory.bind] at tail
    dsimp only [invokeList,answers] at tail
    rw [List.append_assoc] at tail
    exact congrArg (List.cons _) tail

end JsProof.Test262.ForOf.Lexical

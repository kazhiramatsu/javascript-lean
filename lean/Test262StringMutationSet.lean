import Test262StringMutationGet

/-! Assignment and deletion always use the evaluated base object.
Only successful writes and deletions are shared by both Script modes.
Constructor aliases are resolved before evaluating the argument. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMutation
open Objects
open Objects.Strings
open StringScripts (World getter)
open PrimitiveHome (key)
open Values (Datum Text)

inductive Right where
  | literal (s : Text)
  | toString
  deriving Lean.ToExpr

def rhs (h : World) : Right → Option (Objects.Value × World)
  | .literal s => some (.primitive (.text s),h)
  | .toString => read h 0 Conversion.toStringKey

def write (h : World) (base : Source) (k : Key) (x : Right) := do
  let (.object i,t) ← reference h base | none
  let (v,u) ← rhs t x
  Member.write getter u i k v .assignment

def Wrote (h : World) (base : Source) (k : Key) (x : Right) (w : World) :=
  ∃ i t v u, reference h base = some (.object i,t) ∧ rhs t x = some (v,u) ∧
    Set getter u i k v (.object i) 3 (.normal true,w)

theorem write_iff : write h base k x = some w ↔ Wrote h base k x w := by
  constructor
  · intro ok
    obtain ⟨⟨r,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
    cases r with
    | primitive | symbol => cases rest
    | object i =>
      obtain ⟨⟨v,u⟩,second,last⟩ := Assign.bind_some_iff.mp rest
      cases Member.write_iff.mp last with
      | assignment set => exact ⟨i,t,v,u,first,second,set⟩
  · rintro ⟨i,t,v,u,first,second,set⟩
    rw [write,first]
    change (rhs t x).bind (fun p => Member.write getter p.2 i k p.1 .assignment) = _
    rw [second]
    exact Member.write_iff.mpr (.assignment set)

def remove (h : World) : Option World := do
  let (.object i,t) ← reference h .prototype | none
  let (.normal true,u) ← Deletion.remove t i Conversion.toStringKey | none
  return u

def Removed (h w : World) :=
  ∃ i t, reference h .prototype = some (.object i,t) ∧
    Deletion.Removed t i Conversion.toStringKey (.normal true,w)

theorem remove_iff : remove h = some w ↔ Removed h w := by
  constructor
  · intro ok
    obtain ⟨⟨r,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
    cases r with
    | primitive | symbol => cases rest
    | object i =>
      obtain ⟨⟨c,u⟩,second,last⟩ := Assign.bind_some_iff.mp rest
      cases c with
      | typeError | throwValue => cases last
      | normal b =>
        cases b <;> cases last
        exact ⟨i,t,first,Deletion.remove_iff.mp second⟩
  · rintro ⟨i,t,first,second⟩
    rw [remove,first]
    refine Assign.bind_some_iff.mpr ⟨_,rfl,?_⟩
    dsimp only
    rw [Deletion.remove_iff.mpr second];rfl

theorem both_modes (ok : Removed h w) (strict : Bool) :
    ∃ i t, reference h .prototype = some (.object i,t) ∧
      (Deletion.remove t i Conversion.toStringKey).map (Deletion.enforce strict) =
        some (.normal true,w) ∧ w.extra = t.extra ∧
      ∀ j, j ≠ i → w.node j = t.node j := by
  obtain ⟨i,t,first,action⟩ := ok
  refine ⟨i,t,first,?_,?_,fun j diff => (action.frame diff).1⟩
  · rw [Deletion.remove_iff.mpr action];rfl
  · cases action <;> rfl

def aliasValue (h : World) : Option (Objects.Value × World) := do
  let (.object i,t) ← reference h .prototype | none
  read t i (key "constructor")

theorem alias_read (ok : aliasValue h = some (v,t)) :
    ∃ i u, reference h .prototype = some (.object i,u) ∧
      Get getter u i (key "constructor") (.object i) 3 (.normal v,t) := by
  obtain ⟨⟨r,u⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  cases r with
  | primitive | symbol => cases rest
  | object i => exact ⟨i,u,first,read_iff.mp rest⟩

def construct (h : World) (base : Source) (d : Datum) : Option (Objects.Value × World) := do
  let (fn,t) ← reference h base
  guard (fn = .object 35)
  let (.normal v,u) ← Creation.run StringCreation.realm t true (.supplied (.primitive d) none) | none
  return (v,u)

def Constructed (h : World) (base : Source) (d : Datum) (v : Objects.Value) (u : World) :=
  ∃ t, reference h base = some (.object 35,t) ∧ Creation.Executed StringCreation.realm t true
    (.supplied (.primitive d) none) (.normal v,u)

theorem construct_iff : construct h base d = some (v,u) ↔ Constructed h base d v u := by
  constructor
  · intro ok
    obtain ⟨⟨fn,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
    by_cases eq : fn = .object 35
    · subst fn
      obtain ⟨⟨c,w⟩,ran,last⟩ := Assign.bind_some_iff.mp
        (show (do
          let (.normal x,z) ← Creation.run StringCreation.realm t true (.supplied (.primitive d) none)
            | none
          pure (x,z)) = some (v,u) from rest)
      cases c <;> cases last
      exact ⟨t,first,Creation.run_iff.mp ran⟩
    · simp only [guard,eq,ite_false] at rest
      cases rest
  · rintro ⟨t,first,ran⟩
    rw [construct,first]
    change (do
      let (.normal x,z) ← Creation.run StringCreation.realm t true (.supplied (.primitive d) none)
        | none
      pure (x,z)) = _
    rw [Creation.run_iff.mpr ran];rfl

end JsProof.Test262.StringMutation

import ObjectRegExpFlagsLaws

/-! A prototype can provide the built-in flags getter. Run its eight
reads only if ordinary descriptor search resolves to that getter.
A data property or a different accessor shadows it completely. A
failed nested lookup remains outside the bounded model. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.RegExpFlags
variable {S : Type}

def builtin (id : ObjectId) : Option Descriptor → Bool
  | some (.accessor (some g) ..) => decide (id = g)
  | _ => false

def access (call : Calls S) (id fuel : Nat) (h : Heap S) (i : ObjectId) (k : Key) :
    Option (Outcome S Value) := do
  let hit ← search h i k fuel
  let d := hit.map Found.descriptor
  if builtin id d then run call fuel h (.object i)
  else return readDescriptor call h (.object i) d

def Accessed (call : Calls S) (id fuel : Nat) (h : Heap S) (i : ObjectId) (k : Key)
    (out : Outcome S Value) :=
  ∃ hit, Search h i k fuel hit ∧
    if builtin id (hit.map Found.descriptor) then Executed call fuel h (.object i) out
    else Read call h (.object i) (hit.map Found.descriptor) out

variable {id : ObjectId} {call : Calls S} {h : Heap S} {out : Outcome S Value}

theorem access_iff : access call id fuel h i k = some out ↔
    Accessed call id fuel h i k out := by
  constructor
  · intro hit
    cases eq : search h i k fuel with
    | none => rw [access,eq] at hit; cases hit
    | some d =>
      refine ⟨d,search_iff.mpr eq,?_⟩
      rw [access,eq] at hit
      dsimp only [Bind.bind,Option.bind] at hit
      split
      next yes => rw [ite_eq_left yes] at hit; exact run_iff.mp hit
      next no => rw [ite_eq_right no] at hit; exact read_iff.mpr (Option.some.inj hit)
  · rintro ⟨d,found,result⟩
    rw [access,found.run]
    dsimp only [Bind.bind,Option.bind]
    split
    next yes => rw [ite_eq_left yes] at result; exact run_iff.mpr result
    next no => rw [ite_eq_right no] at result; exact congrArg some (read_iff.mp result)

theorem shadow (found : Search h i k fuel d)
    (other : builtin id (d.map Found.descriptor) = false) :
    access call id fuel h i k = get call h i k (.object i) fuel := by
  rw [access,get,found.run]
  dsimp only [Bind.bind,Option.bind]
  rw [other]
  rfl

theorem inherited (found : Search h i k fuel
    (some ⟨base,.accessor (some id) setter enumerable configurable⟩)) :
    access call id fuel h i k = run call fuel h (.object i) := by
  rw [access,found.run]
  dsimp only [Bind.bind,Option.bind,Option.map,builtin]
  exact ite_eq_left (decide_eq_true rfl)

end JsProof.Objects.RegExpFlags

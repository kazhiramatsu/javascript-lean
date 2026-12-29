import Test262JSONContainerShape
import Test262JSONValue

/-! Every successful interpretation builds a heap from the reserved
initial nodes using only the array and record productions. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONHeap
open Objects
open Objects.Assign (bind_some_iff)
open ModuleJSON.Data (Shape Input ReadValue entries container read initial trim)
open GeneratorMeta (V Store)

def Preserves (run : ReadValue) : Prop :=
  ∀ {h xs v out tail}, Created h → run h xs = some (v,out,tail) → Created out

theorem entries_created {kind n o run} (ready : Built kind n o) (inside : Preserves run)
    (fuel : Nat) : Preserves (entries kind run fuel n o) := by
  induction fuel generalizing n o with
  | zero => intro h xs v out tail _ impossible; cases impossible
  | succ fuel ih =>
    intro h xs v out tail memory ok
    rw [entries] at ok
    obtain ⟨⟨k,keyRest⟩,label,ok⟩ := bind_some_iff.mp ok
    obtain ⟨⟨x,t,bodyRest⟩,value,ok⟩ := bind_some_iff.mp ok
    have valid := inside memory value
    have next := Built.next (v := x) ready label
    dsimp only at ok
    cases clean : trim bodyRest with
    | nil => rw [clean] at ok; cases ok
    | cons c rest =>
      rw [clean] at ok
      dsimp only at ok
      cases closed : c == kind.close with
      | true =>
        rw [closed] at ok
        cases ok
        exact .append valid next
      | false =>
        rw [closed] at ok
        obtain ⟨_,_,more⟩ := bind_some_iff.mp ok
        exact ih next valid more

theorem container_created {run} (inside : Preserves run) (kind : Shape) :
    Preserves (container kind run) := by
  intro h xs v out tail memory ok
  rw [container] at ok
  cases clean : trim xs with
  | nil => rw [clean] at ok; cases ok
  | cons c rest =>
    rw [clean] at ok
    dsimp only at ok
    cases closed : c == kind.close with
    | true => rw [closed] at ok; cases ok; exact .append memory (.empty (kind:=kind))
    | false =>
      rw [closed] at ok
      exact entries_created (.empty (kind:=kind)) inside xs.length memory ok

theorem read_created (fuel : Nat) : Preserves (read fuel) := by
  induction fuel with
  | zero => intro h xs v out tail _ impossible; cases impossible
  | succ fuel ih =>
    intro h xs v out tail memory ok
    rw [ModuleJSON.Data.read] at ok
    -- Decide each literal prefix constructively. The generic splitter
    -- for the wildcard branch of this lexer uses classical choice.
    generalize leading : trim xs = head at ok
    by_cases obj : head = '{' :: head.tail
    · rw [obj] at ok; exact container_created ih .record memory ok
    by_cases arr : head = '[' :: head.tail
    · rw [arr] at ok; exact container_created ih .array memory ok
    by_cases str : head = '"' :: head.tail
    · rw [str] at ok
      obtain ⟨⟨_,_⟩,_,eq⟩ := bind_some_iff.mp ok
      cases eq; exact memory
    by_cases nil : head = 'n'::'u'::'l'::'l'::head.drop 4
    · rw [nil] at ok; cases ok; exact memory
    by_cases no : head = 'f'::'a'::'l'::'s'::'e'::head.drop 5
    · rw [no] at ok; cases ok; exact memory
    by_cases yes : head = 't'::'r'::'u'::'e'::head.drop 4
    · rw [yes] at ok; cases ok; exact memory
    rw [ModuleJSON.Data.read.match_3.eq_7 _ head _ _ _ _ _ _ _
      (fun _ h => obj (by rw [h]; rfl)) (fun _ h => arr (by rw [h]; rfl))
      (fun _ h => str (by rw [h]; rfl)) (fun _ h => nil (by rw [h]; rfl))
      (fun _ h => no (by rw [h]; rfl)) (fun _ h => yes (by rw [h]; rfl))] at ok
    obtain ⟨⟨_,_⟩,_,eq⟩ := bind_some_iff.mp ok
    cases eq; exact memory

theorem created {xs v h} (body : JSONGrammar.Meaning xs v h) : Created h := by
  cases body with
  | atom => exact .seed
  | container heap =>
    obtain ⟨_,_,_,read,_⟩ := heap
    exact read_created _ .seed read

end JsProof.Test262.JSONHeap

import ObjectIntlDateFractionBind
import ObjectGeneratorValidate

/-!
Generator validation, ordered suspension, lexical indices and completion of the local zip generator. Fold only equal pairs of dense arrays. The second array can be single-date output when no comparison observes source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateFraction
open Generator (Resumed Steps Valid Phase)
open ArrayJoin (item)
open Values (Number)
set_option exponentiation.threshold 4096

inductive Cursor where
  | start | yielded (i : Nat) | done

def Cursor.phase : Cursor → Phase
  | .start => .suspendedStart
  | .yielded _ => .suspendedYield
  | .done => .completed

def Cursor.index : Cursor → Nat
  | .start => 0
  | .yielded i => i+1
  | .done => 0

def point : Nat → Cursor
  | 0 => .start
  | n+1 => .yielded n

theorem atPoint (k : Nat) : (point k).index = k := by cases k <;> rfl

def generatorId (n : Nat) := 2+n+n

def machine (n : Nat) : Steps Unit Cursor Cursor (Option (List Value)) where
  slot s i := if i = generatorId n then .present () s.phase s else .noState
  done _ _ := some (.normal none,.done)
  start _ atStep :=
    let i := atStep.context.index
    if i < n then some (.normal (some (triple n i)),.yielded i)
    else some (.normal none,.done)

def Resume (n : Nat) (s : Cursor) (out : Option (List Value)) (z : Cursor) :=
  Resumed (machine n) s () (.object (generatorId n)) (.normal out,z)

theorem ready (n i : Nat) :
    Valid ((machine n).slot (point i)) () (.object (generatorId n)) ⟨generatorId n,(point i).phase,point i⟩ :=
  ⟨rfl,ite_eq_left rfl,by cases i <;> intro eq <;> cases eq⟩

theorem more {n i : Nat} (inside : i < n) :
    Resume n (point i) (some (triple n i)) (point (i+1)) := by
  apply Resumed.enter (ready n i) (by cases i <;> intro eq <;> cases eq)
  dsimp only [machine]
  rw [atPoint,ite_eq_left inside]
  rfl

theorem last (n : Nat) : Resume n (point n) none .done := by
  apply Resumed.enter (ready n n) (by cases n <;> intro eq <;> cases eq)
  dsimp only [machine]
  rw [atPoint,ite_eq_right (Nat.lt_irrefl _)]

theorem noEarlyStop {n i} (inside : i < n) {t} (bad : Resume n (point i) none t) : False := by
  cases Generator.Resumed.unique (more inside) bad

def Lengths (xs : List Row) (other : Bool) :=
  inspect (pair xs other) 0 Assign.lengthKey (.primitive (.number (.ofNat xs.length))) ∧
  inspect (pair xs other) 1 Assign.lengthKey (.primitive (.number (.ofNat xs.length)))

theorem lengths (xs : List Row) (other) : Lengths xs other := by
  have size (k) : (array xs k).own Assign.lengthKey = some (Arrays.lengthDesc xs.length true) := by
    change some (Arrays.lengthDesc (references xs k).length true) = _
    rw [referenceLength]
  exact ⟨fun _ => ⟨_,.own (o:=array xs 2) rfl (size _),.data⟩,
    fun _ => ⟨_,.own (o:=array xs (2+xs.length)) rfl (size _),.data⟩⟩

/-- The generator emits one entry triple per matching row. Its local cursor
    increments after resumption, so there is no post-loop element read. -/
inductive Loop (xs : List Row) (other : Bool) : Nat → List Row → Prop where
  | complete : i = xs.length → Resume xs.length (point i) none .done → Loop xs other i []
  | next : i < xs.length → item xs i = some e → Step xs other i e →
      Resume xs.length (point i) (some (triple xs.length i)) (point (i+1)) →
      Destructured xs.length i → Loop xs other (i+1) rest → Loop xs other i (e::rest)

variable {xs : List Row}

theorem loop (small : xs.length ≤ Arrays.maxLength) (other : Bool)
    (k : Nat) (ys : List Row) (len : k + ys.length = xs.length)
    (seen : ∀ j, item xs (k+j) = item ys j) : Loop xs other k ys := by
  induction ys generalizing k with
  | nil =>
    have equal : k = xs.length := len
    cases equal.symm
    exact .complete rfl (last _)
  | cons e ys ih =>
    have member : item xs k = some e := seen 0
    have tail : k+1+ys.length = xs.length := by rw [Nat.add_assoc,Nat.add_comm 1];exact len
    have inside : k < xs.length := Nat.le_trans (Nat.le_add_right (k+1) _) (Nat.le_of_eq tail)
    refine .next inside member (step small member _) (more inside) (destructured ..) (ih _ tail ?_)
    intro j
    rw [Nat.add_assoc,Nat.add_comm 1]
    exact seen (j+1)

structure Zipped (xs : List Row) (other : Bool) : Prop where
  made : ∀ base, Arrays.literal none ((references xs base).map some) = some (array xs base)
  lengths : Lengths xs other
  observed : Loop xs other 0 xs

theorem zipped (small : xs.length ≤ Arrays.maxLength) (other : Bool) : Zipped xs other := by
  refine ⟨?_,lengths ..,loop small _ 0 _ (Nat.zero_add _) (fun j => by rw [Nat.zero_add])⟩
  intro base
  have count : (references xs base).length ≤ Arrays.maxLength := by rw [referenceLength];exact small
  rw [Arrays.literal,List.length_map,ite_eq_left count]
  rfl

end JsProof.Objects.Intl.DateFraction

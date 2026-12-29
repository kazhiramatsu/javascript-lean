import ObjectJSONReviver

/-! Relational rules for ordered effects. Both forms of abrupt
completion bypass the continuation without discarding its heap.
Normal boolean answers to Delete and CreateDataProperty have the
same continuation, even when false. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Reviver
open JsProof.Values (Text)

abbrev Rule (S A : Type) := Outcome S A → Prop

inductive Through {S A B : Type} (first : Rule S A) (next : A → Heap S → Rule S B) :
    Rule S B where
  | error : first (.typeError,h) → Through first next (.typeError,h)
  | throw : first (.throwValue v,h) → Through first next (.throwValue v,h)
  | normal : first (.normal a,h) → next a h out → Through first next out

variable {S A B : Type}

def Fact (act : Action S A) : Rule S A := fun out => act = some out

def Models (act : Action S A) (rule : Rule S A) := ∀ out, act = some out ↔ rule out

theorem fact (act : Action S A) : Models act (Fact act) := fun _ => Iff.rfl

theorem compose {a : Action S A} {b : A → Heap S → Action S B}
    {P : Rule S A} {Q : A → Heap S → Rule S B}
    (first : Models a P) (next : ∀ x t, Models (b x t) (Q x t)) :
    Models (thenDo a b) (Through P Q) := by
  intro out
  constructor
  · intro ok
    unfold thenDo at ok
    cases one : a with
    | none => rw [one] at ok; cases ok
    | some result =>
      obtain ⟨r,h⟩ := result
      rw [one] at ok
      cases r with
      | normal value => exact .normal ((first _).mp one) ((next value h _).mp ok)
      | typeError => cases ok; exact .error ((first _).mp one)
      | throwValue => cases ok; exact .throw ((first _).mp one)
  · intro steps
    cases steps with
    | error hit | throw hit => rw [thenDo,(first _).mpr hit]; rfl
    | normal hit more => rw [thenDo,(first _).mpr hit]; exact (next _ _ _).mpr more

def Names (ops : Ops S) (h : Heap S) (i : ObjectId) : Rule S (List Text) :=
  Through (Fact (ops.isArray h i)) fun array t =>
    if array then Through (Fact (ops.length t i)) fun n u =>
      fun out => out = (.normal ((List.range n).map index),u)
    else Fact (ops.keys t i)

theorem names_model (ops : Ops S) (h : Heap S) (i : ObjectId) :
    Models (names ops h i) (Names ops h i) := by
  apply compose (fact _)
  intro array t
  cases array with
  | false => exact fact _
  | true =>
    apply compose (fact _)
    intro n u out
    exact ⟨fun ok => (Option.some.inj ok).symm, fun eq => congrArg some eq.symm⟩

def Update (ops : Ops S) (i : ObjectId) (k : Text) (x : Value) (h : Heap S) : Rule S Bool :=
  if x = .undef then Fact (ops.remove h i k) else Fact (ops.createData h i k x)

theorem update_model (ops : Ops S) (i : ObjectId) (k : Text) (x : Value) (h : Heap S) :
    Models (update ops i k x h) (Update ops i k x h) := by
  unfold update Update
  by_cases missing : x = .undef
  · rw [ite_eq_left missing,ite_eq_left missing]; exact fact _
  · rw [ite_eq_right missing,ite_eq_right missing]; exact fact _

abbrev Visit (S : Type) := Edition → Heap S → ObjectId → Text → Rule S Value

def Each (ops : Ops S) (visit : Visit S) (info : Text → Edition) (i : ObjectId) :
    List Text → Heap S → Rule S Unit
  | [],s => fun out => out = (.normal (),s)
  | k::ks,s =>
    Through (visit (info k) s i k) fun v t =>
      Through (Update ops i k v t) fun _ u => Each ops visit info i ks u

def Descend (ops : Ops S) (visit : Visit S) (edition : Edition)
    (v : Value) (h : Heap S) : Rule S Unit :=
  match v with
  | .primitive _ | .symbol _ => fun out => out = (.normal (),h)
  | .object i => Through (Names ops h i) (Each ops visit (edition.descend v) i)

def Trace (ops : Ops S) : Nat → Visit S
  | 0,_,_,_,_ => fun _ => False
  | fuel+1,edition,h,holder,k =>
    Through (Fact (ops.get h holder k)) fun v t =>
      Through (Descend ops (Trace ops fuel) edition v t) fun _ u =>
        Fact (ops.call u holder k v (edition.context v))

end JsProof.Objects.Reviver

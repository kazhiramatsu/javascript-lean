import FlowIntrinsicPath

/-!
Read-only assertions on a given input heap. A successful trace must
return that very heap. Sequencing uses the state produced by the first
assertion, so checking the second on the same input needs a proof of
preservation. This applies to paths and descriptor metadata as well as
the comparison of a value returned by a property access.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicPlans
open Objects IntrinsicOwn
open GeneratorMeta (V key flag ascii)
open Flow (Runs)
variable {S A B : Type} {h t u : Heap S} {i j gl proto : ObjectId}
  {k : Key} {v x : V} {o : Object} {d : Descriptor} {b : Bool}
  {p : IntrinsicOwn.Program} {site : Address} {a : Assertion}
  {callable : ObjectId → Prop} {xs ys : List Assertion}
variable {sys : Machine S}

def Checks (h : Heap S) (op : Code S Unit) (P : Prop) :=
  ∀ {t}, Runs system op h () t ↔ P ∧ h = t

variable {P Q : Prop} {left right : Code S Unit}

theorem Checks.trace (checked : Checks h left P) :
    Trace left h () t ↔ P ∧ h = t := trace_iff.trans checked

theorem Checks.congr (checked : Checks h left P) (eq : P ↔ Q) :
    Checks h left Q :=
  fun {_} => checked.trans (and_congr_left' eq)

theorem Checks.both (a : Checks h left P) (b : Checks h right Q) :
    Checks h (seq left right) (P ∧ Q) := by
  intro t
  rw [seq_iff]
  constructor
  · rintro ⟨_,first,last⟩
    obtain ⟨fst,rfl⟩ := a.mp first
    obtain ⟨snd,eq⟩ := b.mp last
    exact ⟨⟨fst,snd⟩,eq⟩
  · rintro ⟨⟨fst,snd⟩,eq⟩
    exact ⟨_,a.mpr ⟨fst,rfl⟩,b.mpr ⟨snd,eq⟩⟩

theorem Checks.yes : Checks h (.done ()) True :=
  fun {_} => Runs.done_iff.trans (and_congr_left' ⟨fun _ => trivial,fun _ => rfl⟩)

theorem Checks.test (P : Prop) [Decidable P] :
    Checks h (ensure (decide P)) P :=
  fun {_} => ensure_iff.trans (and_congr_left' decide_eq_true_iff)

theorem Checks.get (i : ObjectId) (k : Key) (v : V) :
    Checks h (equal i k v) (Reads h i k v) := fun {_} => equal_iff

def expect {A : Type} [DecidableEq A] (op : Code S A) (expected : A) : Code S Unit :=
  op.bind fun actual => ensure (decide (actual = expected))

theorem Checks.actual {op : Code S A} [DecidableEq A] {expected : A}
    (read : ∀ {t}, Runs system op h expected t ↔ P ∧ h = t) :
    Checks h (expect op expected) P := by
  intro t
  rw [IntrinsicPlans.expect,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,got,last⟩
    obtain ⟨yes,rfl⟩ := ensure_iff.mp last
    cases of_decide_eq_true yes
    exact read.mp got
  · intro checked
    exact ⟨_,_,read.mpr checked,ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩

theorem Checks.resolve (i : ObjectId) (path : IntrinsicType.Path) (v : V) :
    Checks h (expect (IntrinsicTypeComposition.resolve i path) v)
      (IntrinsicType.Resolves h i path v) :=
  Checks.actual fun {_} => IntrinsicTypeComposition.resolve_iff

theorem Checks.slot (i : ObjectId) (k : Key) (d : Descriptor) :
    Checks h (expect (descriptor i k) d) (HasSlot h i k d) :=
  Checks.actual fun {_} => descriptor_iff

end JsProof.Test262.IntrinsicPlans

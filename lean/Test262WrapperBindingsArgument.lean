import Test262WrapperInheritance
import ObjectToDescriptor

/-! Direct new Boolean and new Number applied to no argument or
integer literals. A new ordinary Object as Boolean's argument is
allocated first. Dynamic wrappers, aliases and user conversion hooks
would need additional conversion rules. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.WrapperBindings
open Objects
open Values (Datum Number)
open BoxedBrand (World State)
open WrapperInheritance (Wrapper Made initial)

inductive Argument where
  | literal (n : Option Nat)
  | plain
  deriving Repr, Lean.ToExpr

def Argument.allowed : Wrapper → Argument → Bool
  | .numeric,.plain => false
  | _,_ => true

def Argument.data (w : Wrapper) : Argument → Datum
  | .literal n => w.input n
  | .plain => .flag true

def Ready (h : World) : Prop :=
  ∀ i o, initial.node i = some o → h.node i = some o

theorem ready : Ready initial := fun _ _ hit => hit

theorem retained {h t : World} {o : Object} {i : ObjectId}
    (start : Ready h) (new : Boxing.New h o i t) : Ready t :=
  fun j old hit => new.kept _ _ (start j old hit)

inductive Converted (h : World) : Wrapper → Argument → Datum → World → Prop where
  | defaultNumber : Converted h .numeric (.literal none) (.number .posZero) h
  | number : Converted h .numeric (.literal (some n)) (.number (.ofNat n)) h
  | defaultBoolean : Converted h .boolean (.literal none) (.flag Datum.undef.truth) h
  | boolean : Converted h .boolean (.literal (some n))
      (.flag (Number.ofNat n).truth) h
  | plain : Boxing.New h (Boxing.blank 0) i t →
      t = (Boxing.allocated h 0).heap →
      (∀ r : Boxing.Realm State, r.objectPrototype = 0 →
        Boxing.run r h .construct .undef = some (Boxing.allocated h 0)) →
      Converted h .boolean .plain (.flag (Objects.Properties.truthy (.object i))) t

theorem converted {h : World} {w : Wrapper} {a : Argument} (start : Ready h)
    (permitted : Argument.allowed w a = true) :
    ∃ t, Converted h w a (Argument.data w a) t ∧ Ready t ∧
      w.family.accepts (Argument.data w a) = true := by
  cases a with
  | plain =>
    cases w with
    | numeric => cases permitted
    | boolean =>
      have built := (Boxing.allocated_new h 0).1
      refine ⟨_,.plain built rfl ?_,retained start built,rfl⟩
      intro r proto
      rw [← proto]
      rfl
  | literal n =>
    cases w <;> cases n with
    | none => exact ⟨h,by constructor,start,rfl⟩
    | some x =>
      first
      | exact ⟨h,.number,start,rfl⟩
      | exact ⟨h,by
          have ok := Converted.boolean (h := h) (n := x)
          rw [Number.natural_truth] at ok
          exact ok,start,rfl⟩

theorem direct_link {h t : World} {w : Wrapper} {d : Datum} {i : ObjectId}
    (made : Made h w d i t) (r : Boxing.Realm State) :
    Lineage.isPrototypeOf r t (.object w.proto) (.object i) = some (.normal true,t) := by
  apply (Lineage.object_test r ?_).1
  rw [Lineage.contains,made.fresh.shape,Option.bind_some]
  have valid := Heap.node_lt made.fresh.shape
  cases eq : t.nodes.length with
  | zero => rw [eq] at valid; exact False.elim (Nat.not_lt_zero _ valid)
  | succ n => exact ite_eq_left rfl

end JsProof.Test262.WrapperBindings

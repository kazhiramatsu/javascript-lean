import Test262IntlAPI
import Test262IntrinsicVerifyRead
import Test262TemporalGetter
import Test262DataProbe
import Test262BuiltinProbe
import ObjectToDescriptor

/-!
ECMA-402 (2026), §§10–19. Reading the descriptor never invokes its
accessor. Distinguish a missing optional Locale extension from a present
getter that returns undefined. The caseFirst tests branch before reading
the descriptor. A direct numeric test assumes support for the kn key.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlGetter
open Objects
open GeneratorMeta (ascii str key num V)
open IntrinsicOwn (HasSlot Reads Fresh Part getOwnDescriptor)

inductive Form where
  | variable | descriptor | getter | ifDescriptor | ifGetter
  deriving Repr, DecidableEq, Lean.ToExpr

def Form.guarded : Form → Bool
  | .ifDescriptor | .ifGetter => true
  | _ => false

def Form.enters (f : Form) (v : V) : Bool :=
  match f with
  | .ifDescriptor => Objects.Properties.truthy v
  | .ifGetter => !Properties.same v .undef
  | _ => true

theorem enters (f : Form) (j : ObjectId) : f.enters (.object j) = true := by cases f <;> rfl

theorem skipped {f : Form} (guarded : f.guarded = true) : f.enters .undef = false := by
  cases f <;> first | rfl | cases guarded

inductive Field where
  | length | name
  deriving Repr, DecidableEq, Lean.ToExpr

def Field.slot (property : String) : Field → DataProbe.Slot
  | .length => ⟨key "length",num 0,false,true⟩
  | .name => ⟨key "name",.primitive (.text (ascii "get " ++ ascii property)),false,true⟩

theorem different (q : String) (f : Field) : (f.slot q).initial ≠ DataProbe.trial := by
  cases f <;> intro eq <;> cases eq

inductive Test where
  | accessor
  | metadata (field : Field) (value : V)
  deriving Lean.ToExpr

structure Program where
  family : String
  property : String
  form : Form
  test : Test
  deriving Lean.ToExpr

def Program.attr (p : Program) := key p.property

def Test.check (property : String) : Test → Bool
  | .accessor => true
  | .metadata field value => Properties.same value (field.slot property).initial

def Test.Correct (property : String) : Test → Prop
  | .accessor => True
  | .metadata field value => value = (field.slot property).initial

theorem correct {q : String} {t : Test} (ok : t.check q = true) : t.Correct q := by
  cases t with
  | accessor => trivial
  | metadata f v => exact (Properties.same_iff _ _).mp ok

def check (p : Program) : Bool :=
  TemporalGetter.registered p.property (IntlAPI.getters p.family) &&
  (if p.property = "caseFirst" then p.form.guarded else true) &&
  p.test.check p.property

def field := TemporalGetter.field

variable {S : Type}

/-- A proof about a getter's own data is needed only when observed. -/
def Required (h : Heap S) (g : ObjectId) (q : String) : Test → Prop
  | .accessor => True
  | .metadata f _ => HasSlot h g (f.slot q).key (f.slot q).descriptor

def Tested (h : Heap S) (i j g : ObjectId) (q : String) : Test → Prop
  | .accessor => Reads h j Part.setter.key .undef ∧
      BuiltinProbe.AccessorProbe h i (key q) g
  | .metadata f value =>
      Reads h g (f.slot q).key value ∧
      ∀ call, ∃ after, DataProbe.Outcome (f.slot q) call h g after ∧
        DataProbe.After (f.slot q) h g after ∧
        ∀ u, DataProbe.Outcome (f.slot q) call h g u → u = after

theorem tested {p : Program} {h : Heap S} {i j g : ObjectId}
    (ok : p.test.Correct p.property) (own : HasSlot h i p.attr (field g))
    (setter : Reads h j Part.setter.key .undef) (req : Required h g p.property p.test) :
    Tested h i j g p.property p.test := by
  cases action : p.test with
  | accessor =>
    obtain ⟨_,node,hit⟩ := own
    exact ⟨setter,BuiltinProbe.accessor_probe node hit⟩
  | metadata f v =>
    rw [action] at ok req
    obtain ⟨_,node,hit⟩ := req
    change v = _ at ok
    subst v
    refine ⟨IntrinsicOwn.reads node hit,fun call =>
      DataProbe.executes (f.slot p.property) call node hit ?_ (different _ _)⟩
    cases f <;> intro _ <;> rfl

end JsProof.Test262.IntlGetter

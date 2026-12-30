import ObjectIntlOptionsProjectedFields
import ObjectIntlResultSlots

/-!
ECMA-402 2026 §§17.1.1 and 17.3.2. GetOption for both fields,
including conversion of compactDisplay for every notation. The output
projection contains exactly these two slots on the same fresh object.
No locale data is needed for the selected properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.PluralNotation
open Values (Text)
open Options (Decision ascii field convert)
open OptionsProjected (Field)
open Options.Record (Bag read initial fetched string)
open ResultField (Visible)

def mode := Field.notation
def display := Field.compact

def getOption (k : Field) (b : Bag) : Option (Outcome Unit Decision) :=
  let v := read b k.key
  if v = .undef then some (.normal (.accepted k.fallback), initial b)
  else convert Options.Range.ops k.choices v (initial b)

structure ReadAs (k : Field) (b : Bag) (d : Decision) : Prop where
  read : ∀ call, Get call (initial b) 1 (field k.key) (.object 1) 2
    (.normal (Options.Record.read b k.key),initial b)
  converted : getOption k b = some (.normal d,initial b)

theorem chose {k b d} (ok : getOption k b = some (.normal d,initial b)) : ReadAs k b d :=
  ⟨fetched _ _,ok⟩

structure Projection where
  form : Text
  label : Text
  deriving DecidableEq, Repr, Lean.ToExpr

def Projection.compact (x : Projection) :=
  if x.form = ascii "compact" then some (string x.label) else none

def Projection.record (x : Projection) :=
  let start := ResultField.slot mode.key (some (string x.form))
  match x.compact with
  | none => start
  | some v => start.put (field display.key) (.fresh v)

theorem fields (x : Projection) :
    x.record.prototype = some 0 ∧
    x.record.own (field mode.key) = some (.fresh (string x.form)) ∧
    x.record.own (field display.key) = x.compact.map Descriptor.fresh := by
  rw [Projection.record]
  cases x.compact with
  | none => exact ⟨rfl,ResultField.own ..,rfl⟩
  | some v =>
    have ne : field mode.key ≠ field display.key := by decide
    exact ⟨rfl,(Object.own_put_other _ ne _).trans (ResultField.own ..),Object.own_put ..⟩

abbrev Memory := Heap Unit

def resolve (brand : Slots) (x : Projection) (self : Value) (h : Memory) :=
  enter brand Service.plural.name self [] h fun _ _ t =>
    some (.normal (t.allocate x.record).1,(t.allocate x.record).2)

structure Observed (x : Projection) (old : Slots) (self : ObjectId) (h : Memory)
    (i : ObjectId) (t : Memory) : Prop where
  entered : resolve (register old self .plural) x (.object self) h = some (.normal i,t)
  fresh : h.node i = none
  installed : t.node i = some x.record
  form : Visible t i mode.key (some (string x.form))
  label : Visible t i display.key x.compact

def Returned (x : Projection) :=
  ∀ old self h root, Heap.node h 0 = some root → root.prototype = none →
    root.own (field mode.key) = none → root.own (field display.key) = none →
    ∃ i t, Observed x old self h i t

theorem returned (x : Projection) : Returned x := by
  intro old self h parent atParent quiet form label
  have made := h.node_allocate x.record
  have prior := Heap.allocate_preserves atParent x.record
  have shape := fields x
  refine ⟨_,_,?_,h.allocate_fresh x.record,made,
    ResultField.visible made shape.1 shape.2.1 prior form quiet,
    ResultField.visible made shape.1 shape.2.2 prior label quiet⟩
  rw [resolve,accepts (initialized_here _ _ _)]

structure Correct (b : Bag) (form out : Text) (shown : Option Value) : Prop where
  notationRead : ReadAs mode b (.accepted form)
  displayRead : ReadAs display b (.accepted out)
  defined : (Projection.mk form out).compact = shown
  result : Returned ⟨form,out⟩

def check (b : Bag) (form out : Text) (shown : Option Value) : Bool :=
  decide (getOption mode b = some (.normal (.accepted form),initial b)) &&
  decide (getOption display b = some (.normal (.accepted out),initial b)) &&
  decide ((Projection.mk form out).compact = shown)

theorem correct {b form out shown} (ok : check b form out shown = true) :
    Correct b form out shown := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨chose (of_decide_eq_true ok.1.1),chose (of_decide_eq_true ok.1.2),
    of_decide_eq_true ok.2,returned _⟩

end JsProof.Objects.Intl.PluralNotation

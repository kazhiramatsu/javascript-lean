import ObjectIntlCollatorRequestedOptions

/-!
Connect each request using an extension, an options record or both
to a fresh result descriptor. Execute the support-discovery loop before
the two assertion loops. Each field is assumed active with its finite
domain supported. The default value of either field is unconstrained.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorRequested
open Values (Text)
open Options (field)
open Options.Record (ordinary)
open CollatorKeys

def request (d : Data) (b : Base) (f : Field) (ext opt : Option Literal) :=
  d.result .sort b.tag f.axis (ext.map Literal.option) (opt.map Literal.option)

def discover (d : Data) (b : Base) (f : Field) :=
  f.options.map fun x => (request d b f none (some x)).value

structure Collected (d : Data) (b : Base) (f : Field) (m : Preference.Features)
    (v : Literal) (ext opt : Option Literal) : Prop where
  body : (request d b f ext opt).value = v
  active : f.axis.visible m = true
  fields : ∀ h, Readback h m f.axis (request d b f ext opt)
  tag : ∀ x, ext = some x → Language.parts (extension b f x) = language b f x
  assigned : ∀ x, opt = some x → ∀ ops h,
    let t : Trial := ⟨f.axis,b.tag,(ext.map Literal.option).getD [],x⟩
    Set ops (fresh ordinary) 1 (field f.axis.name) x.value (.object 1) 2
      (.normal true, fresh t.options) ∧
    CollatorKeys.Read h t.options (field f.axis.name) x.value

theorem collect {d b f m v ext opt}
    (has : (Field.axis f).visible m = true)
    (tag : ∀ x, ext = some x → Language.parts (extension b f x) = language b f x)
    (ok : (request d b f ext opt).value = v) :
    Collected d b f m v ext opt :=
  ⟨ok,has,fun h => readback h _ _ _,tag,fun x _ ops h =>
    let t : Trial := ⟨f.axis,b.tag,(ext.map Literal.option).getD [],x⟩
    ⟨setOption t ops,option_read h t⟩⟩

structure Iteration (d : Data) (b : Base) (f : Field) (m : Preference.Features)
    (v : Literal) : Prop where
  known : Collected d b f m v none (some v)
  viaTag : Collected d b f m v (some v) none
  override : ∃ y, other f v = some y ∧ v.option ≠ y.option ∧
    Collected d b f m v (some y) (some v)

theorem iteration {d b f m v} (ok : Available d b f) (visible : f.axis.visible m = true)
    (member : v ∈ f.options) : Iteration d b f m v := by
  have r := value member b
  have hv := ok.has v member
  refine ⟨?_,?_,?_⟩
  · apply collect visible (by intro x e;cases e)
    change present f.axis (pick (d.rows .sort (d.best b.tag) f.axis) none (some v.option)).system = _
    rw [ok.best,wins hv];exact r.form
  · apply collect visible (by intro x e;cases e;exact r.tag)
    change present f.axis (pick (d.rows .sort (d.best b.tag) f.axis) (some v.option) none).system = _
    rw [ok.best,supported hv];exact r.form
  · obtain ⟨y,hy,h,ne⟩ := r.changed
    refine ⟨y,h,ne,collect visible (by intro x e;cases e;exact (value hy b).tag) ?_⟩
    change present f.axis (pick (d.rows .sort (d.best b.tag) f.axis)
      (some y.option) (some v.option)).system = _
    rw [ok.best,changed (ok.has y hy) hv ne];exact r.form

private theorem visits {g : Literal → Literal} (xs : List Literal)
    (ok : ∀ x ∈ xs, g x = x) : xs.map g = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,ok x (.head _),ih (fun y hy => ok y (.tail _ hy))]

structure Complete (d : Data) (b : Base) (f : Field) (m : Preference.Features) : Prop where
  base : CurrencyBase.getLocaleBaseName b.tag = some b.tag
  stable : d.best b.tag = b.tag
  discovered : (discover d b f).foldl push [] = f.options
  checks : ∀ v ∈ f.options, Iteration d b f m v

theorem complete {d b f m} (ok : Available d b f) (visible : f.axis.visible m = true) :
    Complete d b f m := by
  have run := fun v hv => iteration ok visible (v:=v) hv
  refine ⟨helper b,ok.best,?_,run⟩
  rw [discover,visits f.options (fun v hv => (run v hv).known.body),discovers]

end JsProof.Objects.Intl.CollatorRequested

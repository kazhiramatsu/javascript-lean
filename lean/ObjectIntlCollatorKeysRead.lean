import ObjectIntlCollatorKeysInput

/-!
Project only properties the program reads. The two optional
extensions either materialize as fresh own data properties or fail the
hasOwnProperty guard and skip all assertions for this iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorKeys
open Values (Text)
open Options (field)
open Options.Record (ordinary localeKey string)
open Preference (Features)

def surface (f : Features) (a : Axis) (r : Answer) :=
  let o := ordinary.put localeKey (.fresh (string r.locale))
  if a.visible f then o.put (field a.name) (.fresh r.value.value) else o

def presentField (f : Features) (a : Axis) (r : Answer) :=
  if a.visible f then some (Descriptor.fresh r.value.value) else none

def Read (h : Heap Unit) (o : Object) (k : Key) (v : Value) :=
  ∀ call, Get call (h.allocate o).2 h.nodes.length k (.object h.nodes.length)
    1 (.normal v,(h.allocate o).2)

structure Readback (h : Heap Unit) (f : Features) (a : Axis) (r : Answer) : Prop where
  fresh : h.node h.nodes.length = none
  own : (surface f a r).own (field a.name) = presentField f a r
  locale : Read h (surface f a r) localeKey (string r.locale)
  value : a.visible f = true → Read h (surface f a r) (field a.name) r.value.value

theorem fetch {o : Object} {k v} (h : Heap Unit) (own : o.own k = some (.fresh v)) :
    Read h o k v :=
  fun _ => ⟨_,.own (h.node_allocate _) own,.data⟩

theorem hidden {a f} (no : Axis.visible f a = false) (r) :
    (surface f a r).own (field a.name) = none := by
  rw [surface,no]
  cases a <;> rfl

theorem readback (h : Heap Unit) (f : Features) (a : Axis) (r : Answer) :
    Readback h f a r := by
  refine ⟨h.allocate_fresh (surface f a r),?_,?_,?_⟩
  · unfold presentField
    cases eq : a.visible f with
    | false => exact hidden eq r
    | true => rw [surface,eq]; exact Object.own_put _ _ _
  · apply fetch
    rw [surface]
    cases a <;> cases f with | mk k n => cases k <;> cases n <;> rfl
  · intro yes
    apply fetch
    rw [surface,yes];exact Object.own_put _ _ _

def Trial.options (t : Trial) : Object :=
  ordinary.put (field t.axis.name) (.fresh t.option.value)

theorem option_read (h : Heap Unit) (t : Trial) :
    Read h t.options (field t.axis.name) t.option.value :=
  fetch h (Object.own_put _ _ _)

def inspected (t : Trial) (d : Data) (f : Features) :=
  if t.axis.visible f then some (t.apply d) else none

theorem skips {f t} (absent : (Trial.axis t).visible f = false) (d : Data) :
    inspected t d f = none ∧
    (surface f t.axis (t.apply d)).own (field t.axis.name) = none := by
  rw [inspected,absent]
  exact ⟨rfl,hidden absent _⟩

end JsProof.Objects.Intl.CollatorKeys

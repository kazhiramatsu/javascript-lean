import Test262RegExpSourceRealm

/-! Symbolic source rendering and direct flag or lastIndex reads.
The same deterministic renderer and slot environment serve both
receivers. Getter resolution always follows the actual heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpObservation
open Objects
open RegExpDisplay (Original Slots Render)
open StringFlags (Realm prototype)
open RegExpSource (fn)
open RegExpFlags (Flag)

inductive Field where
  | source
  | flag (f : Flag)
  | index
  deriving Repr, DecidableEq, Lean.ToExpr

def field (name : String) : Option Field :=
  if name = "source" then some .source
  else if name = "lastIndex" then some .index
  else (RegExpFlags.order.find? fun f => f.spelling == name).map Field.flag

def Field.key : Field → Key
  | .source => RegExpConstructor.sourceKey
  | .index => RegExpExec.lastKey
  | .flag f => f.key

def Field.value (render : Render) (x : Original) : Field → Objects.Value
  | .source => .primitive (.text (render x))
  | .index => RegExpConstructor.zero
  | .flag f => .primitive (.flag (x.flags.contains f.unit))

def indexProp (i : ObjectId) := Found.mk i (.data RegExpConstructor.zero true false false)

def inspect (r : Realm) (i : ObjectId) (x : Original) : Field → Bool
  | .source => RegExpSource.native r.heap i
  | .index => decide (search r.heap i RegExpExec.lastKey 3 = some (some (indexProp i)))
  | .flag f => decide (StringFlags.original r.scope i = some x.flags ∧
      search r.heap i f.key 3 = some (some (RegExpModifier.accessor f)))

def callbacks (r : Realm) (slots : Slots) (render : Render) :=
  RegExpDisplay.calls prototype fn slots render (StringFlags.getter r.scope)

def Read (r : Realm) (i : ObjectId) (x : Original) (f : Field) (slots : Slots) (render : Render) :=
  Get (callbacks r slots render) r.heap i f.key (.object i) 3 (.normal (f.value render x),r.heap)

theorem distinct (f : Flag) : StringFlags.reading f ≠ fn := by cases f <;> decide

theorem read {slots : Slots} (ok : inspect r i x f = true) (source : slots i = some x)
    (render : Render) : Read r i x f slots render := by
  cases f with
  | source => exact RegExpDisplay.inherited source (RegExpSource.available ok) render _
  | index => exact ⟨_,search_iff.mpr (of_decide_eq_true ok),read_iff.mpr rfl⟩
  | flag f =>
    obtain ⟨codes,search⟩ := of_decide_eq_true ok
    refine ⟨_,search_iff.mpr search,read_iff.mpr ?_⟩
    change callbacks r slots render (StringFlags.reading f) (.object i) [] r.heap = _
    rw [callbacks,RegExpDisplay.calls,ite_eq_right (distinct f),StringFlags.getter,StringFlags.found]
    dsimp only
    rw [RegExpFlags.has_slot (slot:=StringFlags.original r.scope) codes]
    rfl

def equal (r : Realm) (i j : ObjectId) (x : Original) (f : Field) :=
  inspect r j x f && inspect r i x f

def Equal (r : Realm) (i j : ObjectId) (x : Original) (f : Field) :=
  ∀ slots : Slots, slots i = some x → slots j = some x → ∀ render,
    Read r j x f slots render ∧ Read r i x f slots render

theorem equal_read (ok : equal r i j x f = true) : Equal r i j x f := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  exact fun _ a b render => ⟨read left b render,read right a render⟩

theorem realized (i j : ObjectId) (x : Original) :
    ∃ slots : Slots, slots i = some x ∧ slots j = some x ∧
      ∀ k, k ≠ i → k ≠ j → slots k = none := by
  refine ⟨fun k => if k = i ∨ k = j then some x else none,?_,?_,?_⟩
  · exact ite_eq_left (.inl rfl)
  · exact ite_eq_left (.inr rfl)
  · intro k a b
    exact ite_eq_right fun hit => b (hit.resolve_left a)

inductive EqualAll (r : Realm) (i j : ObjectId) (x : Original) : List Field → Prop where
  | done : EqualAll r i j x []
  | cons : Equal r i j x f → EqualAll r i j x fs → EqualAll r i j x (f :: fs)

theorem compared {fs : List Field} (ok : fs.all (equal r i j x) = true) : EqualAll r i j x fs := by
  induction fs with
  | nil => exact .done
  | cons f fs ih =>
    rw [List.all_cons] at ok
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .cons (equal_read one) (ih rest)

end JsProof.Test262.RegExpObservation

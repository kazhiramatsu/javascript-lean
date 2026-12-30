import ObjectIntlChoiceValue

/-!
ECMA-402 §9.2.11 and §§13–14, 18–19. The value of a selected
initialized slot is observable in resolvedOptions independently of all
locale data. This fragment excludes options that affect a different
slot or depend on another user-supplied option.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Choice
open Values (Text)

inductive Target where
  | listType | listStyle | durationStyle | relativeNumeric | relativeStyle | granularity
  deriving Repr, Lean.ToExpr, DecidableEq

def Target.owner : Target → Service
  | .listType | .listStyle => .list
  | .durationStyle => .duration
  | .relativeNumeric | .relativeStyle => .relative
  | .granularity => .segmenter

def Target.key : Target → String
  | .listType => "type"
  | .listStyle | .durationStyle | .relativeStyle => "style"
  | .relativeNumeric => "numeric"
  | .granularity => "granularity"

def Target.defaultText : Target → Text
  | .listType => ascii "conjunction"
  | .listStyle | .relativeStyle => ascii "long"
  | .durationStyle => ascii "short"
  | .relativeNumeric => ascii "always"
  | .granularity => ascii "grapheme"

def Target.site (k : Target) : Site := ⟨k.owner,false⟩
def Target.property (k : Target) : Getter := ⟨field k.key,true,false⟩
def Target.choices (k : Target) : List String :=
  (k.site.choices k.property.name).getD []

theorem listed (k : Target) :
    k.site.choices k.property.name = some k.choices := by cases k <;> rfl

theorem fallback (k : Target) :
    validate k.choices k.defaultText = .accepted k.defaultText := by cases k <;> rfl

theorem reached (k : Target) :
    k.property.reached k.owner k.site.schedule = true := by cases k <;> rfl

variable {k : Target} {v : Input} {expected : Text}

def fromValue (k : Target) (id : SymbolId) (v : Input) (actual : Value) (h : Store) :=
  if actual = .undef then some (Completion.normal (Decision.accepted k.defaultText),h)
  else convert (ops id v) k.choices actual h

def getChoice (k : Target) (id : SymbolId) (v : Input) :=
  select k.owner Coercion.reject 3 k.property.name (fromValue k id v) k.site.schedule
    (realm k.property v)

def check (k : Target) (v : Input) (expected : Text) :=
  match v.text with
  | none => decide (k.defaultText = expected)
  | some text => Strings.allowed text && decide (validate k.choices text = Decision.accepted expected)

structure Initialized (k : Target) (v : Input) (expected : Text) : Prop where
  options : ∀ box, k.site.prepare box (realm k.property v) (.object 3) =
    some ⟨.normal 3,realm k.property v,[]⟩
  reads : ReadTo k.owner Coercion.reject (realm k.property v) 3 k.property.name v.value k.site.schedule
  other : ∀ key, key ≠ k.property.name →
    Get Coercion.reject (realm k.property v) 3 key (.object 3) 2 (.normal .undef,realm k.property v)
  accepted : ∀ id, getChoice k id v = some (.normal (.accepted expected),realm k.property v)
  member : validate k.choices expected = .accepted expected

theorem read (k : Target) (v : Input) :
    ReadTo k.owner Coercion.reject (realm k.property v) 3 k.property.name v.value k.site.schedule :=
  (literal_data k.property _).read rfl rfl (reached k) Coercion.reject

theorem omission (k : Target) (v : Input) {key} (ne : key ≠ k.property.name) :
    Get Coercion.reject (realm k.property v) 3 key (.object 3) 2 (.normal .undef,realm k.property v) :=
  ⟨none,.parent (o:=k.property.literalBag v.value) rfl ((literal_data _ _).other key ne)
    rfl (.missing (o:={}) rfl rfl rfl),.absent⟩

theorem chosen (ok : check k v expected = true) :
    Initialized k v expected := by
  refine ⟨fun box => k.site.object box _ _,read k v,fun _ ne => omission k v ne,?_,?_⟩
  · intro id
    rw [getChoice,(read k v).select_eq]
    unfold check at ok
    split at ok
    next missing =>
      cases v with
      | missing => rw [← of_decide_eq_true ok]; rfl
      | string | method => cases missing
    next t found =>
      rw [Bool.and_eq_true,decide_eq_true_eq] at ok
      have ne : v.value ≠ .undef := by cases v <;> cases found <;> intro absurd <;> cases absurd
      have converted : Strings.toText (ops id v) (realm k.property v) v.value =
          some (.normal t,realm k.property v) := Strings.coerce_iff.mpr (coerced _ _ _ _ found ok.1)
      rw [fromValue,ite_eq_right ne,convert,guard,ite_eq_left ne,converted]
      change some (Completion.normal (validate k.choices t),realm k.property v) = _
      rw [ok.2]
  · unfold check at ok
    split at ok
    next => rw [← of_decide_eq_true ok]; exact fallback k
    next t _ =>
      rw [Bool.and_eq_true,decide_eq_true_eq] at ok
      have eq := ok.2
      unfold validate at eq
      split at eq
      · cases eq; exact ok.2
      · cases eq

end JsProof.Objects.Intl.Options.Choice

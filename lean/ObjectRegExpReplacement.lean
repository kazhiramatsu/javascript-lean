import ObjectRegExpSubstitution

/-! ECMA-262 (2025) §22.2.6.11 steps 15.k–l. A callable sees
undefined as thisArgument and the raw groups value. The template
branch performs ToObject first when a groups value is present.
Boxing of non-null primitives is supplied by the surrounding realm. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpReplace
open Values (Text)
open RegExpExec (Ops)
open Outcome (after Follows Then)

abbrev Boxer (S : Type) := Heap S → Value → Option (ObjectId × Heap S)

def unboxed : Boxer S := fun _ _ => none

def argument : Capture → Value
  | none => .undef
  | some s => .primitive (.text s)

def parameters (s : Text) (m : Material) :=
  let tail : List Value := [.primitive (.number (.ofNat m.position)),.primitive (.text s)]
  .primitive (.text m.matched) :: m.captures.map argument ++
    (if m.groups = .undef then tail else tail ++ [m.groups])

theorem arity (s : Text) (m : Material) :
    (parameters s m).length = m.captures.length + (if m.groups = .undef then 3 else 4) := by
  unfold parameters
  dsimp only
  split <;> simp only [List.length_append,List.length_map,List.length_cons,List.length_nil] <;> rfl

variable {S : Type} {ops : Ops S} {s : Text} {box : Boxer S} {m : Material} {h : Heap S}

def functional (ops : Ops S) (s : Text) (m : Material) (f : Value) (h : Heap S) :=
  after (ops.strings.conversion.call h f .undef (parameters s m))
    fun value t => Strings.toText ops.strings t value

def Applied (ops : Ops S) (s : Text) (m : Material) (f : Value) (h : Heap S) :=
  Then (ops.strings.conversion.call h f .undef (parameters s m))
    fun value t => Strings.Coerced ops.strings t value .string ops.strings.codec.asText

theorem functional_iff : functional ops s m f h = some out ↔ Applied ops s m f h out :=
  Outcome.then_iff fun _ _ => Strings.coerce_iff

theorem callback_failed
    (bad : ops.strings.conversion.call h f .undef (parameters s m) = some (.throwValue e,t)) :
    functional ops s m f h = some (.throwValue e,t) :=
  functional_iff.mpr (.thrown bad)

def asGroups (box : Boxer S) (h : Heap S) (v : Value) :
    Option (Outcome S (Option ObjectId)) :=
  if v = .undef then some (.normal none,h)
  else if v = .primitive .null then some (.typeError,h)
  else match v with
    | .object i => some (.normal (some i),h)
    | _ => (box h v).map fun p => (.normal (some p.1),p.2)

inductive Groups (box : Boxer S) (h : Heap S) : Value → Outcome S (Option ObjectId) → Prop where
  | absent : Groups box h .undef (.normal none,h)
  | invalid : Groups box h (.primitive .null) (.typeError,h)
  | object : Groups box h (.object i) (.normal (some i),h)
  | wrapped : v ≠ .undef → v ≠ .primitive .null → (∀ i, v ≠ .object i) →
      box h v = some (j,t) → Groups box h v (.normal (some j),t)

theorem groups_iff : asGroups box h v = some out ↔ Groups box h v out := by
  constructor
  · intro ok
    unfold asGroups at ok
    split at ok
    next eq => cases eq;cases ok;exact .absent
    next ne =>
      split at ok
      next eq => cases eq;cases ok;exact .invalid
      next nn =>
        split at ok
        next => cases ok;exact .object
        next notObject =>
          obtain ⟨⟨j,t⟩,hit,rfl⟩ := Assign.map_some ok
          exact .wrapped ne nn notObject hit
  · intro ok
    cases ok with
    | absent | invalid | object => rfl
    | wrapped ne nn no hit =>
      rw [asGroups,ite_eq_right ne,ite_eq_right nn]
      rw [hit]
      rfl
      exact no

def replacement (ops : Ops S) (box : Boxer S) (s : Text) (m : Material)
    (h : Heap S) : Mode → Option (Outcome S Text)
  | .function f => functional ops s m f h
  | .template text =>
    after (asGroups box h m.groups) fun g t => substitute ops s m g text t

def Replaced (ops : Ops S) (box : Boxer S) (s : Text) (m : Material)
    (h : Heap S) : Mode → Outcome S Text → Prop
  | .function f => Applied ops s m f h
  | .template text =>
    Follows (Groups box h m.groups) fun g t => Expands ops s m g text t

theorem replacement_iff : replacement ops box s m h mode = some out ↔
    Replaced ops box s m h mode out := by
  cases mode with
  | function => exact functional_iff
  | template => exact Outcome.after_iff (fun _ => groups_iff) fun _ _ => substitute_iff

theorem null_groups (ops : Ops S) (box : Boxer S) (s : Text) (none : m.groups = .primitive .null)
    (h : Heap S) (template : Text) :
    replacement ops box s m h (.template template) = some (.typeError,h) :=
  replacement_iff.mpr (.typeError (by rw [none];exact .invalid))

end JsProof.Objects.RegExpReplace

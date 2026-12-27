import ObjectIsArray
import ObjectLineageErrors

/-!
ECMA-262 (2025) §20.1.3.6. Classify the original object before the
effectful @@toStringTag read. Only a primitive string overrides the
built-in tag. Preserve arbitrary UTF-16 units and all effects of Get.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Tagging
open Values

def tagKey := Key.symbol 0

def ascii (s : String) : Text := (bytes s).map Char.toNat

def surround (s : Text) : Value := .primitive (.text (ascii "[object " ++ s ++ ascii "]"))

structure Slots where
  arguments : Bool := false
  callable : Bool := false
  errorData : Bool := false
  booleanData : Bool := false
  numberData : Bool := false
  stringData : Bool := false
  dateValue : Bool := false
  regExpMatcher : Bool := false
  deriving Repr, Lean.ToExpr, DecidableEq

def builtin (array : Bool) (s : Slots) : Text := ascii (
  if array then "Array"
  else if s.arguments then "Arguments"
  else if s.callable then "Function"
  else if s.errorData then "Error"
  else if s.booleanData then "Boolean"
  else if s.numberData then "Number"
  else if s.stringData then "String"
  else if s.dateValue then "Date"
  else if s.regExpMatcher then "RegExp"
  else "Object")

def render (fallback : Text) : Value → Value
  | .primitive (.text s) => surround s
  | _ => surround fallback

structure Operations (S : Type) where
  realm : Boxing.Realm S
  brands : Arrays.Brands S
  slots : Heap S → ObjectId → Slots
  get : Heap S → ObjectId → Key → Value → Option (Outcome S Value)

variable {S : Type}

def finish (ops : Operations S) (h : Heap S) (i : ObjectId) : Option (Outcome S Value) :=
  match Arrays.classify ops.brands h (.object i) h.nodes.length with
  | some .typeError => some (.typeError,h)
  | some (.normal isArray) =>
    let original := builtin isArray (ops.slots h i)
    (ops.get h i tagKey (.object i)).map (Outcome.map (render original))
  | _ => none

def run (ops : Operations S) (h : Heap S) (v : Value) : Option (Outcome S Value) := do
  if v = .undef then return (.normal (surround (ascii "Undefined")),h)
  if v = .primitive .null then return (.normal (surround (ascii "Null")),h)
  let (.normal i,t) ← Lineage.coerce ops.realm h v | none
  finish ops t i

inductive Describes (ops : Operations S) (h : Heap S) : Value → Outcome S Value → Prop where
  | undef : Describes ops h .undef (.normal (surround (ascii "Undefined")),h)
  | null : Describes ops h (.primitive .null) (.normal (surround (ascii "Null")),h)
  | revoked : Lineage.coerce ops.realm h v = some (.normal i,t) →
      Arrays.Classifies ops.brands t (.object i) .typeError →
      Describes ops h v (.typeError,t)
  | read : Lineage.coerce ops.realm h v = some (.normal i,t) →
      Arrays.Classifies ops.brands t (.object i) (.normal isArray) →
      ops.get t i tagKey (.object i) = some observed →
      Describes ops h v (observed.map (render (builtin isArray (ops.slots t i))))

variable {ops : Operations S} {h t : Heap S} {i : ObjectId} {v : Value}
  {out observed : Outcome S Value} {isArray : Bool}

theorem coerced (input : Lineage.coerce ops.realm h v = some (.normal i,t)) :
    run ops h v = finish ops t i := by
  have nu : v ≠ .undef := by rintro rfl; cases input
  have nn : v ≠ .primitive .null := by rintro rfl; cases input
  rw [run,ite_eq_right nu,ite_eq_right nn,input]
  rfl

theorem sound (ok : run ops h v = some out) : Describes ops h v out := by
  by_cases undef : v = .undef
  · subst v; cases ok; exact .undef
  by_cases null : v = .primitive .null
  · subst v; cases ok; exact .null
  rw [run,ite_eq_right undef,ite_eq_right null] at ok
  cases obj : Lineage.coerce ops.realm h v with
  | none => rw [obj] at ok; cases ok
  | some pair =>
    rw [obj] at ok
    obtain ⟨r,u⟩ := pair
    cases r with
    | normal j =>
      change finish ops u j = some out at ok
      rw [finish] at ok
      cases found : Arrays.classify ops.brands u (.object j) u.nodes.length with
      | none => rw [found] at ok; cases ok
      | some c =>
        rw [found] at ok
        cases c with
        | throwValue => cases ok
        | typeError => cases ok; exact .revoked obj (Arrays.classify_sound found)
        | normal a =>
          cases seen : ops.get u j tagKey (.object j) with
          | none => rw [seen] at ok; cases ok
          | some observation =>
            rw [seen] at ok
            cases ok
            exact .read obj (Arrays.classify_sound found) seen
    | _ => cases ok

def Ordered (ops : Operations S) (h : Heap S) (v : Value) : Prop :=
  ∀ i t, Lineage.coerce ops.realm h v = some (.normal i,t) → ops.brands.Ordered t

theorem complete (valid : Ordered ops h v) (proof : Describes ops h v out) :
    run ops h v = some out := by
  have result {i : ObjectId} {u : Heap S} {r : Completion Bool}
      (coerce : Lineage.coerce ops.realm h v = some (.normal i,u))
      (b : Arrays.Classifies ops.brands u (.object i) r) :
      Arrays.classify ops.brands u (.object i) u.nodes.length = some r := by
    have computed := (Arrays.isArray_iff (valid _ _ coerce)).mpr ⟨b,rfl⟩
    rw [Arrays.isArray] at computed
    cases known : Arrays.classify ops.brands u (.object i) u.nodes.length with
    | none => rw [known] at computed; cases computed
    | some x => rw [known] at computed; cases computed; rfl
  cases proof with
  | undef | null => rfl
  | revoked input found =>
    rw [coerced input,finish,result input found]
  | read input found observed =>
    rw [coerced input,finish,result input found,observed]
    rfl

theorem run_iff (valid : Ordered ops h v) :
    run ops h v = some out ↔ Describes ops h v out := ⟨sound,complete valid⟩

theorem deterministic {out' : Outcome S Value}
    (first : Describes ops h v out) (second : Describes ops h v out') : out = out' := by
  cases first with
  | undef => cases second with
    | undef => rfl
    | revoked bad | read bad => cases bad
  | null => cases second with
    | null => rfl
    | revoked bad | read bad => cases bad
  | revoked input count =>
    cases second with
    | undef | null => cases input
    | revoked other _ =>
      cases Option.some.inj (input.symm.trans other)
      rfl
    | read other live =>
      cases Option.some.inj (input.symm.trans other)
      cases count.deterministic live
  | read input count got =>
    cases second with
    | undef | null => cases input
    | revoked other dead =>
      cases Option.some.inj (input.symm.trans other)
      cases count.deterministic dead
    | read other live seen =>
      cases Option.some.inj (input.symm.trans other)
      cases count.deterministic live
      cases Option.some.inj (got.symm.trans seen)
      rfl

end JsProof.Objects.Tagging

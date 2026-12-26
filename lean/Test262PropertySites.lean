import Test262PropertySyntax
import Test262PropertyHelper
import NumberPrecision

/-! A method table supplies intrinsic signatures independently of any
source program. An entry induces the holder's method and the built-in
function's own name and length under the defaults of ECMA-262 (2025) §18.
The table only covers rows for which those defaults apply. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Properties
open Values Objects

inductive Field where
  | method | name | length
  deriving Repr, Lean.ToExpr

structure Site where
  entry : Method
  field : Field
  deriving Repr, Lean.ToExpr

def Method.locate (m : Method) (s : Statement) : Option Field :=
  if s.target = m.owner ∧ s.property = m.key then some .method
  else if s.target = m.owner ++ [m.key] then
    match s.property with
    | "name" => some .name
    | "length" => some .length
    | _ => none
  else none

-- Refuse ambiguous paths. Selection depends only on the object path and
-- property key, including when the table contains an aliased function name.
private def candidates (s : Statement) : Table → List Site
  | [] => []
  | m :: ms =>
    match m.locate s with
    | none => candidates s ms
    | some f => ⟨m,f⟩ :: candidates s ms

def lookup (table : Table) (s : Statement) : Option Site :=
  match candidates s table with
  | [p] => some p
  | _ => none

-- Changing an expectation cannot change which intrinsic supplies the
-- answer, even when a table has ambiguous rows.
theorem lookup_path_only (table : Table) {a b : Statement}
    (sameTarget : a.target = b.target) (sameKey : a.property = b.property) :
    lookup table a = lookup table b := by
  have fixed : candidates a table = candidates b table := by
    induction table with
    | nil => rfl
    | cons m rest ih =>
      have one : m.locate a = m.locate b := by
        rw [Method.locate,Method.locate,sameTarget,sameKey]
      rw [candidates,candidates,one,ih]
  rw [lookup,lookup,fixed]

private theorem site_of_mem {s : Statement} {table : Table} {p : Site}
    (mem : p ∈ candidates s table) :
    p.entry ∈ table ∧ p.entry.locate s = some p.field := by
  induction table with
  | nil => cases mem
  | cons m rest ih =>
    rw [candidates] at mem
    cases path : m.locate s with
    | none =>
      rw [path] at mem
      exact ⟨.tail _ (ih mem).1,(ih mem).2⟩
    | some f =>
      rw [path] at mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨.head _,path⟩
      · exact ⟨.tail _ (ih later).1,(ih later).2⟩

theorem lookup_site {table : Table} {s : Statement} {p : Site}
    (hit : lookup table s = some p) :
    p.entry ∈ table ∧ p.entry.locate s = some p.field := by
  apply site_of_mem
  unfold lookup at hit
  cases paths : candidates s table with
  | nil => rw [paths] at hit; cases hit
  | cons first rest =>
    rw [paths] at hit
    cases rest <;> cases hit
    exact .head _

-- Decode the table's actual UTF-8 strings. Backslashes and line breaks
-- in a table entry are literal characters. Only a non-ASCII leading byte
-- enters the raw scalar path of the existing UTF-16 decoder.
private def decode : Nat → List Char → Option Text
  | _, [] => some []
  | 0, _ :: _ => none
  | n+1, c :: rest => do
    if c.toNat < 128 then return c.toNat :: (← decode n rest)
    let (units,extra) ← Text.chunk c rest
    return units ++ (← decode n (rest.drop extra))

def Method.decodes (m : Method) : Bool :=
  (decode m.name.utf8ByteSize (bytes m.name)).isSome

private def units (name : String) : Text :=
  (decode name.utf8ByteSize (bytes name)).getD []

-- The parser requires ASCII property keys.
def Statement.key (s : Statement) : Key := .string ((bytes s.property).map Char.toNat)

def Site.writable (p : Site) : Bool :=
  match p.field with
  | .method => true
  | _ => false

def Site.original (p : Site) (fn : ObjectId) : Objects.Value :=
  match p.field with
  | .method => .object fn
  | .name => .primitive (.text (units p.entry.name))
  | .length => .primitive (.number (Number.ofNat p.entry.length))

def Site.descriptor (p : Site) (fn : ObjectId) : Descriptor :=
  .data (p.original fn) p.writable false true

-- propertyHelper.js uses an alternative string, or moves finite positive
-- arities towards zero. A zero arity is probed with 1.
private def alternate (x : Text) : Text :=
  if x = units "unlikelyValue" then units "unlikelyValue2" else units "unlikelyValue"

private def nearby : Nat → Nat
  | 0 => 1
  | n+1 => n

def Site.trial (p : Site) : Objects.Value :=
  match p.field with
  | .method => .primitive (.text (units "unlikelyValue"))
  | .name => .primitive (.text (alternate (units p.entry.name)))
  | .length => .primitive (.number (Number.ofNat (nearby p.entry.length)))

private theorem alternate_ne (s : Text) : s ≠ alternate s := by
  unfold alternate
  split
  next eq => subst s; decide
  next ne => exact ne

private theorem nearby_ne {n : Nat} (ok : n ≤ 2^53) :
    Number.ofNat n ≠ Number.ofNat (nearby n) := by
  have bound : nearby n ≤ 2^53 := by
    cases n with
    | zero => decide
    | succ k => exact Nat.le_trans (Nat.le_succ _) ok
  intro eq
  have bad := Number.natural_injective ok bound eq
  cases n with
  | zero => cases bad
  | succ k => exact Nat.ne_of_gt (Nat.lt_succ_self k) bad

theorem Site.distinct (p : Site) (fn : ObjectId) (safe : p.entry.length ≤ 2^53) :
    p.original fn ≠ p.trial := by
  obtain ⟨entry,field⟩ := p
  cases field with
  | method => intro eq; cases eq
  | name =>
    intro eq
    exact alternate_ne _ (Datum.text.inj (Objects.Value.primitive.inj eq))
  | length =>
    intro eq
    exact nearby_ne safe (Datum.number.inj (Objects.Value.primitive.inj eq))

def Expected.value : Expected → Objects.Value
  | .text s => .primitive (.text s)
  | .number n => .primitive (.number (Number.ofNat n))

def Statement.expects (s : Statement) (actual : Objects.Value) : Bool :=
  match s.value with
  | none => true
  | some v => same v.value actual

theorem Statement.expects_iff (s : Statement) (actual : Objects.Value) :
    s.expects actual = true ↔ ∀ expected, s.value = some expected → expected.value = actual := by
  unfold expects
  cases s.value with
  | none => exact ⟨fun _ _ eq => (by cases eq),fun _ => rfl⟩
  | some v =>
    rw [same_iff]
    exact ⟨fun ok _ eq => (by cases eq; exact ok),fun all => all v rfl⟩

-- A literal can never be identical to a method object. Comparing with a
-- representative function identity therefore works for every identity.
theorem Statement.identity_irrelevant (s : Statement) (p : Site) (fn : ObjectId) :
    s.expects (p.original fn) = s.expects (p.original 0) := by
  obtain ⟨m,field⟩ := p
  cases field with
  | method =>
    unfold expects
    cases s.value with
    | none => rfl
    | some x => cases x <;> rfl
  | _ => rfl

end JsProof.Test262.Properties

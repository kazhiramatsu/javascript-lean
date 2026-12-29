import ObjectToDescriptor
import ObjectDefineOwn
import Test262Assert

/-! Distinguish overwriting an existing writable slot from defining
a nonwritable but configurable data slot twice. Strict equality uses
the result of each actual property read. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.PropertyNaN
open Values Objects
open Objects.Properties (Applied Fields Hooks toDescriptor)

inductive Path where
  | assign
  | define
  deriving Repr, Lean.ToExpr

def prop : Key := .string [112,114,111,112]
def num (x : Number) := Objects.Value.primitive (.number x)
def blank : Objects.Object := {prototype := some 0}

def store (o : Objects.Object) : Heap Unit := ⟨[{},o],()⟩

def updated (path : Path) (x : Number) :=
  match path with
  | .assign => blank.put prop (.fresh (num x))
  | .define => blank.put prop (.data (num x) false false true)

def fields (first : Bool) (x : Number) : Fields :=
  {value := some (num x),configurable := if first then some true else none}

def literal (first : Bool) (x : Number) : Heap Unit :=
  let o := blank.put Objects.Properties.Field.value.key (.fresh (num x))
  let attr := if first then
    o.put Objects.Properties.Field.configurable.key (.fresh (.primitive (.flag true)))
    else o
  ⟨[{},attr],()⟩

def Converts (first : Bool) (x : Number) : Prop :=
  ∀ hooks : Hooks Unit, toDescriptor hooks (literal first x) 2 (.object 1) =
    some (.normal (fields first x),literal first x)

theorem converts (first : Bool) (x : Number) : Converts first x := by
  intro hooks
  cases first <;> rfl

inductive Writes (x y : Number) : Path → Prop where
  | assign :
      (∀ call, Objects.Set call (store blank) 1 prop (num x) (.object 1) 2
        (.normal true,store (updated .assign x))) →
      (∀ call, Objects.Set call (store (updated .assign x)) 1 prop (num y) (.object 1) 2
        (.normal true,store (updated .assign y))) →
      Writes x y .assign
  | define : Converts true x → Applied blank prop (fields true x) (updated .define x) →
      Converts false y → Applied (updated .define x) prop (fields false y) (updated .define y) →
      Writes x y .define

theorem writes (x y : Number) (p : Path) : Writes x y p := by
  cases p with
  | assign => exact .assign (fun _ => set_iff.mpr rfl) (fun _ => set_iff.mpr rfl)
  | define =>
    refine .define (converts _ _) (Objects.Properties.define_iff.mp rfl)
      (converts _ _) (Objects.Properties.define_iff.mp ?_)
    change some (Objects.Properties.install (updated .define x) prop (.data (num y) false false true))
      = some (updated .define y)
    unfold Objects.Properties.install
    split
    next same =>
      change some (Descriptor.data (num x) false false true) =
        some (.data (num y) false false true) at same
      unfold num at same
      cases same; rfl
    next => rfl

def Reads (p : Path) (y : Number) : Prop :=
  ∀ call, Objects.Get call (store (updated p y)) 1 prop (.object 1) 2
    (.normal (num y),store (updated p y))

theorem reads (p : Path) (y : Number) : Reads p y := by
  intro call
  cases p <;> exact get_iff.mpr rfl

def Different (p : Path) (x y : Number) :=
  Writes x y p ∧ Reads p y ∧ Harness.strict (.number y) (.number y) = false

theorem any_payload (p : Path) (x : Number) (w : Binary64)
    (special : Binary64.exponent w = 2047) (nonzero : Binary64.fraction w ≠ 0) :
    Different p x (Number.ofBits w) := by
  rw [(Number.nan_encoding w).mpr ⟨special,nonzero⟩]
  exact ⟨writes _ _ _,reads _ _,rfl⟩

end JsProof.Test262.PropertyNaN

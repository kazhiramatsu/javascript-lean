import ObjectIntlLocaleDirection

/-!
UTS #35 §4.3 after canonicalization. Add missing subtags in lookup order.
Remove by trying language, then region, then script. Retain an opaque
already canonical variant and extension suffix. ECMA-402 returns its
original input when the respective operation signals an error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleLikely
open LocaleDirection (Tag Maximal)
abbrev Table := Tag → Option Maximal

def clean (t : Tag) : Tag := { t with
  writing := if t.writing = some "Zzzz" then none else t.writing
  region := if t.region = some "ZZ" then none else t.region }

def full (t : Tag) : Option Maximal :=
  if t.language = "und" then none
  else match t.writing, t.region with
    | some s, some r => some ⟨t.language,s,r⟩
    | _, _ => none

def fill (t : Tag) (m : Maximal) : Maximal :=
  ⟨if t.language = "und" then m.language else t.language,
   t.writing.getD m.writing, t.region.getD m.region⟩

def probes (t : Tag) := [t,{t with region:=none},{t with writing:=none},⟨t.language,none,none⟩]

def addClean (d : Table) (t : Tag) :=
  match full t with
  | some m => some m
  | none => ((probes t).findSome? d).map (fill t)

def add (d : Table) (t : Tag) := addClean d (clean t)

def trials (m : Maximal) : List Tag :=
  [⟨m.language,none,none⟩,⟨m.language,none,some m.region⟩,⟨m.language,some m.writing,none⟩]

def shrink (d : Table) (m : Maximal) :=
  ((trials m).find? fun t => decide (add d t = some m)).getD m.tag

def maximize (d : Table) (t : Tag) :=
  ((add d t).map Maximal.tag).getD t

def minimize (d : Table) (t : Tag) :=
  ((add d t).map (shrink d)).getD t

inductive Operation where | printed | maximum | minimum
  deriving DecidableEq, Repr, Lean.ToExpr

def applyOp (d : Table) (t : Tag) : Operation → Tag
  | .printed => t
  | .maximum => maximize d t
  | .minimum => minimize d t

structure Canonical where
  base : Tag
  tail : String := ""
  deriving DecidableEq, Repr, Lean.ToExpr

def Canonical.name (c : Canonical) := c.base.name ++ c.tail

def step (d : Table) (op : Operation) (c : Canonical) : Canonical :=
  {c with base := applyOp d c.base op}

theorem extension (d : Table) (op : Operation) (c : Canonical) :
    (step d op c).name = (applyOp d c.base op).name ++ c.tail := rfl

theorem fallback {d t} (absent : add d t = none) :
    maximize d t = t ∧ minimize d t = t := by
  rw [maximize,minimize,absent]; exact ⟨rfl,rfl⟩

theorem agrees (d : Table) (t : Tag) (rtl : String → Option Bool) :
    maximize d t = LocaleDirection.maximize ⟨add d,rtl⟩ t := by
  unfold maximize LocaleDirection.maximize
  dsimp only
  cases add d t <;> rfl

def Complete (m : Maximal) :=
  m.language ≠ "und" ∧ m.writing ≠ "Zzzz" ∧ m.region ≠ "ZZ"

theorem completed (d : Table) {m} (ready : Complete m) : add d m.tag = some m := by
  have ws : some m.writing ≠ some "Zzzz" := fun e => ready.2.1 (Option.some.inj e)
  have rs : some m.region ≠ some "ZZ" := fun e => ready.2.2 (Option.some.inj e)
  unfold add clean Maximal.tag
  dsimp only
  rw [ite_eq_right ws,ite_eq_right rs]
  rw [addClean,full]
  dsimp only
  rw [ite_eq_right ready.1]

/-- The first successful trial wins. All earlier candidates must fail. -/
inductive Preference (d : Table) (m : Maximal) : List Tag → Tag → Prop where
  | none : Preference d m [] m.tag
  | hit : add d t = some m → Preference d m (t::ts) t
  | next : add d t ≠ some m → Preference d m ts r → Preference d m (t::ts) r

theorem preferred (d : Table) (m : Maximal) (xs : List Tag) :
    Preference d m xs ((xs.find? fun t => decide (add d t = some m)).getD m.tag) := by
  induction xs with
  | nil => exact .none
  | cons t ts ih =>
    rw [List.find?_cons]
    cases decEq (add d t) (some m) with
    | isTrue hit => rw [decide_eq_true hit]; exact .hit hit
    | isFalse miss => rw [decide_eq_false miss]; exact .next miss ih

theorem represented {m d xs t} (ready : Complete m) (first : Preference d m xs t) :
    add d t = some m := by
  induction first with
  | none => exact completed d ready
  | hit hit => exact hit
  | next _ _ ih => exact ih

theorem round_trip {d t m} (hit : add d t = some m) (ready : Complete m) :
    maximize d (maximize d t) = maximize d t ∧
    maximize d (minimize d t) = maximize d t ∧
    minimize d (maximize d t) = minimize d t ∧
    minimize d (minimize d t) = minimize d t := by
  have min : add d (shrink d m) = some m := represented ready (preferred ..)
  have left : minimize d t = shrink d m := by rw [minimize,hit];rfl
  have right : maximize d t = m.tag := by rw [maximize,hit];rfl
  rw [left,right]
  unfold maximize minimize
  rw [completed d ready,min]
  exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Objects.Intl.LocaleLikely

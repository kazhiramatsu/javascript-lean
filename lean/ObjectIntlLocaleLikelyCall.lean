import ObjectIntlLocaleLikelyData

/-!
Use a small, closed projection of UTS #35 Annex C and CLDR release-49
supplementalMetadata language aliases. Only one initial variant may be
consumed here. A suffix supplied by the source reader is already in
canonical order and cannot contain another alias in this fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleLikely
open LocaleDirection (Tag Prepared)
open Options (ascii)

structure Input where
  initial : Tag
  rest : String := ""
  deriving DecidableEq, Repr, Lean.ToExpr

def Input.text (r : Input) := r.initial.name ++ r.rest
def Input.spelling (r : Input) : Tag := ⟨r.text,none,none⟩

def language : String → String
  | "mo" => "ro"
  | "aar" => "aa"
  | "heb" => "he"
  | "ces" => "cs"
  | s => s

def consume : String → String → Option String
  | "art","-lojban" => some "jbo"
  | "cel","-gaulish" => some "xtg"
  | "zh","-guoyu" => some "zh"
  | "zh","-hakka" => some "hak"
  | "zh","-xiang" => some "hsn"
  | "hy","-arevmda" => some "hyw"
  | lang,"-arevela" => some lang
  | _,_ => none

def Input.canonical (r : Input) : Canonical :=
  let t := {r.initial with language:=language r.initial.language}
  match consume t.language r.rest with
  | some replacement => ⟨{t with language:=replacement},""⟩
  | none => ⟨t,r.rest⟩

structure Check where
  op : Operation
  before : Input
  expected : String
  deriving DecidableEq, Repr, Lean.ToExpr

def Check.answer (c : Check) (d : Table) := step d c.op c.before.canonical

def Check.valid (c : Check) := c.before.spelling.accepted &&
  decide ((c.answer sample).name = c.expected)

def observed (d : Table) (c : Check) (tail : String) :=
  (c.answer d).name ++ tail

structure Proven (c : Check) : Prop where
  initialized : ∀ (S : Type) proto (h : Heap S), Prepared c.before.spelling proto h
  inhabited : Agrees sample c.before.canonical.base
  answer : ∀ d, Agrees d c.before.canonical.base →
    ∀ tail, observed d c tail = c.expected ++ tail

theorem prove {c : Check} (ok : c.valid = true) : Proven c := by
  rw [Check.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨fun _ _ _ => LocaleDirection.prepared ok.1 _ _,consistent _,?_⟩
  intro d agree tail
  have equal : c.answer d = c.answer sample := by
    rw [Check.answer,Check.answer,step,step,sameOp agree]
  rw [observed,equal,ok.2]

/-- A chained call on an unknown tag is unchanged when maximization fails.
In the success case, all four compositions have a deterministic projection. -/
theorem repeated (d : Table) (t : Tag)
    (complete : ∀ m, add d t = some m → Complete m) :
    maximize d (maximize d t) = maximize d t ∧
    maximize d (minimize d t) = maximize d t ∧
    minimize d (maximize d t) = minimize d t ∧
    minimize d (minimize d t) = minimize d t := by
  cases outcome : add d t with
  | some m => exact round_trip outcome (complete m outcome)
  | none =>
    obtain ⟨left,right⟩ := fallback outcome
    rw [left,right]
    exact ⟨left,left,rfl,right⟩

end JsProof.Objects.Intl.LocaleLikely

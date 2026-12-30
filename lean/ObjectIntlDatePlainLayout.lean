import ObjectIntlDatePlainWords

/-!
FormatDateTimePattern and partitioned range output. A restricted best-fit schedule may insert separators and hour-cycle day periods. Match fields by requested column, treating a zone as a separate request. This is an explicit locale-data condition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DatePlain
open Values (Text)
open DateConflict (Field)
open Options (ascii)

inductive KeyPart where
  | literal
  | column (k : Field)
  deriving DecidableEq, Repr, Lean.ToExpr

def KeyPart.text : KeyPart → Text
  | .literal => ascii "literal"
  | .column k => ascii k.name

structure Entry where
  key : KeyPart
  text : Text
  deriving Repr, Lean.ToExpr

def render : List Entry → Text
  | [] => []
  | x::xs => x.text ++ render xs

def zone := KeyPart.column .zone
theorem zone_name (k : KeyPart) :
    k.text = ascii "timeZoneName" ↔ k = zone := by
  cases k with
  | literal => decide +kernel
  | column f => cases f <;> decide +kernel

/-- A host may insert a dayPeriod in a numeric hour pattern. -/
inductive Permitted (r : Request) : KeyPart → Prop where
  | literal : Permitted r .literal
  | numeric {f} : f ∈ r.fields → Permitted r (.column f)
  | zoneLabel : r.zone ≠ none → Permitted r zone
  | ampm : Field.hour ∈ r.fields → Permitted r (.column .period)

def Fitted (r : Request) (xs : List Entry) :=
  ∀ e, e ∈ xs → Permitted r e.key

theorem numericOnly (s : Shape) : Field.zone ∉ s.defaults := by
  cases s <;> decide +kernel

theorem absent {s : Shape} {k} (yes : Permitted (plain s) k) :
    k.text ≠ ascii "timeZoneName" := by
  intro found
  have eq := (zone_name _).mp found
  rw [eq] at yes
  cases yes with
  | numeric hit => exact numericOnly s hit
  | zoneLabel h => exact h rfl

theorem forbidden {s : Shape} {xs} (ok : Fitted (plain s) xs) :
    ∀ e, e ∈ xs → e.key.text ≠ ascii "timeZoneName" :=
  fun e seen => absent (ok e seen)

def Independent (xs : List Entry) := ∀ e, e ∈ xs → excludes e.text

theorem separated {xs} (ok : Independent xs) : excludes (render xs) := by
  induction xs with
  | nil => exact fun _ h => nomatch h
  | cons e xs ih =>
    exact tail_excludes (ok e (.head _)) (ih (fun e hit => ok e (.tail _ hit)))

end JsProof.Objects.Intl.DatePlain

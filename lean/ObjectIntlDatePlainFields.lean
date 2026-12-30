import ObjectIntlDateConflictFields
import ObjectTemporalLocaleFormatLayout

/-!
Temporal §§15.4.1 and 15.6.1. Project GetDateTimeFormat onto the required fields, selected defaults and requested zone. The best-fit match is a separate host decision. This branch has no style options or additional era.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DatePlain
open Values (Text)
open DateConflict (Field)
open Options (ascii)

inductive Shape where
  | date | dateTime | monthDay | time | yearMonth
  deriving Repr, Lean.ToExpr, DecidableEq

def Shape.family : Shape → Temporal.Family
  | .date => .date
  | .dateTime => .dateTime
  | .monthDay => .monthDay
  | .time => .time
  | .yearMonth => .yearMonth

def dates : List Field := [.weekday,.year,.month,.day]
def times : List Field := [.period,.hour,.minute,.second,.digits]
def Shape.required : Shape → List Field
  | .date => dates
  | .time => times
  | .monthDay => [.month,.day]
  | .yearMonth => [.year,.month]
  | .dateTime => dates ++ times

def Shape.defaults : Shape → List Field
  | .date => [.year,.month,.day]
  | .time => [.hour,.minute,.second]
  | .monthDay => [.month,.day]
  | .yearMonth => [.year,.month]
  | .dateTime => [.year,.month,.day,.hour,.minute,.second]

structure Request where
  fields : List Field
  zone : Option Text
  deriving Repr, Lean.ToExpr

def get (shape : Shape) (all : Bool) (request : Request) : Option Request :=
  let supplied := fun key => request.fields.any fun x => decide (x = key)
  let selected := shape.required.filter supplied
  let defaults := selected.isEmpty
  let other := (dates ++ times).any supplied
  if defaults && other && !all then none
  else some ⟨if defaults then (if all then shape.defaults ++ request.fields else shape.defaults)
      else if all then request.fields else selected,
    if all then request.zone else none⟩

def onlyZone (style : Text) : Request := ⟨[],some style⟩
def plain (s : Shape) : Request := ⟨s.defaults,none⟩
def regular (style : Text) : Request := ⟨Shape.date.defaults,some style⟩

theorem relevant (s : Shape) (style : Text) :
    get s false (onlyZone style) = some (plain s) ∧
    get .date true (onlyZone style) = some (regular style) := by
  cases s <;> exact ⟨rfl,rfl⟩

def styles := ["long","short","shortOffset","longOffset","shortGeneric","longGeneric"].map ascii

theorem style_valid {style} (member : style ∈ styles) :
    Field.zone.rule.Valid style := by
  change ∃ s ∈ ["short","long","shortOffset","longOffset","shortGeneric","longGeneric"],
    ascii s = style
  rcases member with _|⟨_,m⟩
  · exact ⟨"long",.tail _ (.head _),rfl⟩
  rcases m with _|⟨_,m⟩
  · exact ⟨"short",.head _,rfl⟩
  rcases m with _|⟨_,m⟩
  · exact ⟨"shortOffset",.tail _ (.tail _ (.head _)),rfl⟩
  rcases m with _|⟨_,m⟩
  · exact ⟨"longOffset",.tail _ (.tail _ (.tail _ (.head _))),rfl⟩
  rcases m with _|⟨_,m⟩
  · exact ⟨"shortGeneric",.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),rfl⟩
  rcases m with _|⟨_,m⟩
  · exact ⟨"longGeneric",.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),rfl⟩
  cases m

end JsProof.Objects.Intl.DatePlain

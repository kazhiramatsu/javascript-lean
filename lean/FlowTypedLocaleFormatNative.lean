import FlowTypedLocaleFormatLiteral

/-! A single stable host function supplies each numeric label. Get,
locale invocation and reading its text are separate steps in both the
typed scan and the three-term reference expression. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleFormatComposition
open TypedLocaleFormat
open TypedLocaleFormat.Literal
open Objects (Heap)
open Objects.TypedArrays (Element)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine)
open Flow.Effect (Implements)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open Values (Text Datum)
variable {p : TypedLocaleFormat.Program} {e : Element} {f : Factory} {s : Snapshot}
  {v : V} {sep : Text} {args : List V}
open TypedJoinComposition (indexed indexed_iff)
open Flow.LocaleSchedule (Methods Models)
variable {format : Datum → Text} {i : Nat} {label result : Text}

def labelOf (format : Datum → Text) (v : V) : Code (Heap Unit) (Objects.Completion V) :=
  match v with
  | .primitive d =>
    Flow.Linear.insist (numeric d) (.done (.normal (textValue (format d))))
  | _ => .blocked "not a primitive number"

def methods (s : Snapshot) (format : Datum → Text) : Methods Unit Empty Empty :=
  ⟨indexed s,fun v _ => labelOf format v,plain⟩

theorem models (s : Snapshot) (format : Datum → Text) :
    Models machine (methods s format) (ops s format) := by
  refine ⟨indexed_iff s,?_,plain_iff⟩
  intro v _
  cases v with
  | primitive d =>
    cases d with
    | number | big => exact Implements.done _
    | _ => exact Implements.blocked _
  | _ => exact Implements.blocked _

def One (s : Snapshot) (format : Datum → Text) (i : Nat) (label : Text) :=
  let m := methods s format
  ∃ d, Trace (m.base.get s.record.id (Objects.Assign.indexKey i))
      initial (.normal (.primitive d)) initial ∧
    Trace (m.invoke (.primitive d) []) initial (.normal (textValue label)) initial ∧
    Trace (m.text (textValue label)) initial (.normal label) initial

theorem one_iff : One s format i label ↔ Term s format i label := by
  have ok := models s format
  apply exists_congr
  intro d
  exact and_congr (Implements.trace (ok.base.get _ _))
    (and_congr (Implements.trace (ok.invoke _ _)) (Implements.trace (ok.text _)))

def Triple (s : Snapshot) (format : Datum → Text) (sep result : Text) :=
  Read sep ∧ ∃ x y z, One s format 0 x ∧ One s format 1 y ∧ One s format 2 z ∧
    result = x ++ sep ++ y ++ sep ++ z

theorem triple_iff : Triple s format sep result ↔ Expressed s format sep result := by
  refine and_congr read_iff (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => ?_)
  exact and_congr one_iff (and_congr one_iff (and_congr one_iff Iff.rfl))

end JsProof.Test262.TypedLocaleFormatComposition

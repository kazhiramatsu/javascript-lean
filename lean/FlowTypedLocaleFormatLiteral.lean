import FlowLocaleArray
import FlowTypedLocaleSheet
import Test262TypedLocaleFormat

/-! Obtain the locale separator by joining two ordinary empty strings.
The tag comparison makes a separate join on the fixed ordinary array
using that same separator as an explicit argument. -/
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
open Flow.LocaleSchedule (adapt adapted scan scan_iff)
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open Objects.ArraySearch (Offset truncate)

def plain (v : V) : Code (Heap Unit) (Objects.Completion Text) :=
  match v with
  | .primitive (.text s) => .done (.normal s)
  | _ => .blocked "not a text result"

theorem plain_iff (v : V) :
    Implements machine (plain v) (fun h => Literal.plain h v) := by
  cases v with
  | primitive d =>
    cases d with
    | text => exact Implements.done _
    | _ => exact Implements.blocked _
  | _ => exact Implements.blocked _

def scalar (v : V) : Code (Heap Unit) (Objects.Completion Offset) :=
  match v with
  | .primitive (.number n) => .done (.normal (truncate n))
  | _ => .blocked "not a numeric length"

def fire : Dispatcher Unit Empty Empty := fun _ _ _ => .done .typeError

theorem dispatches : Dispatches machine fire (fun _ _ _ h => (.typeError,h)) :=
  fun _ _ _ => Implements.done (Objects.Completion.typeError (A:=V))

def fields : Flow.IndexSearch.Methods Unit Empty Empty where
  box _ := .blocked "string table does not require boxing"
  get i k := .read fun h => Flow.OrdinaryAccess.get fire i k (.object i) h.nodes.length
  has i k := Flow.ObjectEffect.lift (fun h => base.has h i k)
  convert := scalar

theorem fields_iff : Flow.IndexSearch.Models machine fields base := by
  constructor
  · intro _; exact Implements.blocked _
  · intro i k h out t
    exact Flow.Runs.read_iff.trans
      (Flow.OrdinaryAccess.get_iff dispatches i k (.object i) h.nodes.length)
  · intro _ _; exact Flow.ObjectEffect.atomic _
  · intro v
    cases v with
    | primitive d =>
      cases d with
      | number => exact Implements.done _
      | _ => exact Implements.blocked _
    | _ => exact Implements.blocked _

def strings : Flow.LocaleSchedule.Methods Unit Empty Empty where
  base := fields
  invoke v _ := match v with
    | .primitive (.text _) => .done (.normal v)
    | _ => .blocked "non-string locale call"
  text := plain

theorem strings_iff : Flow.LocaleSchedule.Models machine strings stringOps := by
  refine ⟨fields_iff,?_,plain_iff⟩
  intro v _
  cases v with
  | primitive d =>
    cases d with
    | text => exact Implements.done _
    | _ => exact Implements.blocked _
  | _ => exact Implements.blocked _

def Read (sep : Text) :=
  ∀ args, let m := adapt strings args
    let h := world [] []
    Trace (Flow.IndexSearch.boxed m.base (.object 1)) h (.normal 1) h ∧
      Trace (Flow.JoinSchedule.measure m 1) h (.normal 2) h ∧
      Trace (scan m ⟨1,2,sep⟩ 0 [] 2) h (.normal sep,2) h

theorem read_iff : Read sep ↔ ReadsSeparator sep := by
  apply forall_congr'
  intro args
  let ok := adapted strings_iff args
  exact and_congr (Implements.trace (Flow.IndexSearch.boxed_iff ok.base (.object 1)))
    (and_congr (Implements.trace (Flow.JoinSchedule.measure_iff ok 1))
      (Flow.VM.execution_iff.trans (scan_iff ok)))

def labels : Flow.JoinSchedule.Methods Unit Empty Empty := ⟨fields,plain⟩

theorem labels_iff : Flow.JoinSchedule.Models machine labels joinOps :=
  ⟨fields_iff,plain_iff⟩

def Tags (sep : Text) :=
  let h := world tag1 tag2
  Trace (Flow.LocaleSchedule.join labels (.object 1) (textValue sep)) h
    (.normal (Objects.ArrayJoin.render sep 0 [] [tag1,tag2]),2) h

theorem tags_iff : Tags sep ↔ MakesTags sep :=
  Flow.LocaleSchedule.join_trace labels_iff

end JsProof.Test262.TypedLocaleFormatComposition

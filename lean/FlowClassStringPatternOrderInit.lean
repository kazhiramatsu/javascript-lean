import FlowClassStringOrderProtocol
import FlowClassStringPatternObjectEntry
import FlowClassStringPatternBorrowHome
import Test262StringPatternOrder

/-! Build method-bearing ordinary objects before the receiver.
    A function argument is instead allocated after the member
    lookup, extending the same method table with one fresh identity. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternOrder.OrderFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V)
open StringSplitOrder (Entries Methods protocol)
open StringSplitOrder.OrderFlow (source source_iff table table_models)
open StringPatternBorrow (initial)
open StringPatternBorrow.BorrowFlow (lookup lookup_iff)
open StringPatternObject.ObjectFlow (receiver_iff)

def inputs (xs : Entries) (other : Second) : Code PreparedArgs :=
  (source [] (.object xs)).bind fun
  | (.object i,fs) =>
    match other with
    | .ordinary ys =>
      (source fs (.object ys)).bind fun pair => .done ⟨i,.bound pair.1,pair.2⟩
    | .closure id => .done ⟨i,.later id,fs⟩
  | _ => .blocked "expected object search operand"

theorem inputs_iff {xs b a h} :
    Flow.Runs machine (inputs xs b) initial a h ↔ Allocated xs b a h := by
  rw [inputs,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨v,fs⟩,u,head,rest⟩
    cases v with
    | object i =>
      cases b with
      | ordinary =>
        obtain ⟨⟨_,_⟩,_,other,done⟩ := Flow.Runs.bind_iff.mp rest
        cases done
        exact .ordinary (source_iff.mp head) (source_iff.mp other)
      | closure =>
        cases rest
        exact .closure (source_iff.mp head) (StringPattern.uninitialized _)
    | _ => cases rest
  intro prepared
  cases prepared with
  | ordinary query other =>
    exact ⟨_,_,source_iff.mpr query,.bind (source_iff.mpr other) .done⟩
  | closure query _ => exact ⟨_,_,source_iff.mpr query,.done⟩

def replacement (fs : Methods) : Supply → Code (V × Methods)
  | .bound y => .done (y,fs)
  | .later _ => (StringScripts.StringFlow.allocate node).bind fun i => .done (.object i,extend i fs)

theorem replacement_iff {h fs supply y gs t} :
    Flow.Runs machine (replacement fs supply) h (y,gs) t ↔ argument h fs supply = (y,t,gs) := by
  cases supply <;> rw [Flow.Linear.runs_iff] <;>
    constructor <;> intro eq <;> cases eq <;> rfl

def setup (p : Setup) : Code Invocation :=
  (inputs p.query p.replacement).bind fun a =>
    (StringPatternObject.ObjectFlow.receiver p.subject p.boxed).bind fun v =>
      (StringPatternBorrow.BorrowFlow.lookup (receiver v) .replace).bind fun _ =>
        (replacement a.methods a.supply).bind fun pair =>
          .done ⟨v,a.search,pair.1,pair.2⟩

theorem setup_iff {p x w} :
    Flow.Runs machine (setup p) initial x w ↔ Prepared p x w := by
  rw [setup,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨a,h,first,tail⟩
    obtain ⟨v,t,recv,next⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨_,u,found,rest⟩ := Flow.Runs.bind_iff.mp next
    obtain ⟨⟨y,gs⟩,_,made,done⟩ := Flow.Runs.bind_iff.mp rest
    cases done
    exact ⟨a,h,t,u,inputs_iff.mp first,receiver_iff.mp recv,lookup_iff.mp found,
      replacement_iff.mp made,rfl⟩
  rintro ⟨a,h,t,u,first,recv,found,made,whereAt⟩
  cases x with
  | mk self search y fs =>
    dsimp only at whereAt
    subst search
    exact ⟨a,h,inputs_iff.mpr first,.bind (receiver_iff.mpr recv) (.bind (lookup_iff.mpr found)
      (.bind (replacement_iff.mpr made) .done))⟩

end JsProof.Test262.StringPatternOrder.OrderFlow

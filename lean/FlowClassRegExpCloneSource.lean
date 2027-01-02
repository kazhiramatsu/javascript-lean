import FlowClassRegExpInitialize
import FlowClassRegExpSpeciesPlan

/-! Constructing a splitter differs from constructing a literal from
    untrusted pattern text. Recover [[OriginalSource]] when present.
    Otherwise read source only after a positive IsRegExp result. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PatternConstruction
open Objects
open RegExpConstructor (Ops raw zero ready protoKey sourceKey)
open RegExpMatchAll (Matcher)
open Values (Text)
open ObjectEffect (Code next)
open ReplacementSchedule (proceed)
open Linear (machine)
open Effect (Implements)
variable {S : Type} {m : Methods S} {ops : Ops S}

def select (m : Methods S) (ops : Ops S) (i : ObjectId) (looks : Bool) :
    Code S Empty Empty Objects.Value :=
  match ops.original i with
  | some s => .done (.normal (.primitive (.text s)))
  | none =>
    if looks then OrdinaryAccess.get m.getter i sourceKey (.object i) ops.fuel
    else .done (.normal (.object i))

theorem select_iff (ok : Models m ops) (i looks) :
    Implements machine (select m ops i looks) (RegExpConstructor.select ops i looks) := by
  intro h out t
  rw [select,RegExpConstructor.select]
  cases ops.original i with
  | some => exact Implements.done _
  | none =>
    cases looks with
    | false => exact Implements.done _
    | true => exact OrdinaryAccess.get_iff ok.getter ..

def initClone (m : Methods S) (ops : Ops S) (i : ObjectId) (p : Objects.Value) (f : Text) :=
  next (convert m ops p) fun s =>
    next (PatternActions.text m.strings.conversion ops.strings (.primitive (.text f)))
      (write m ops i s)

theorem initClone_iff (ok : Models m ops) (i p f) :
    Implements machine (initClone m ops i p f)
      (fun h => RegExpConstructor.initPattern ops h i p f) := by
  intro h out t
  dsimp only
  rw [initClone,RegExpConstructor.initPattern]
  refine proceed (convert_iff ok p) ?_
  intro s
  exact proceed (PatternActions.text_iff (ops := ops.strings) ok.strings.convert _)
    (write_iff ok i s)

def cloneAt (m : Methods S) (ops : Ops S) (p : Objects.Value) (f : Text) (proto : Objects.Value) :
    Code S Empty Empty Matcher :=
  if proto = .object ops.proto then .read fun h =>
    let (i,t) := h.allocate (raw ops.proto)
    .write t (initClone m ops i p f)
  else .blocked "unsupported prototype"

theorem cloneAt_iff (ok : Models m ops) (p f proto) :
    Implements machine (cloneAt m ops p f proto) (RegExpConstructor.alloc ops p f proto) := by
  intro h out t
  rw [cloneAt,RegExpConstructor.alloc]
  by_cases yes : proto = .object ops.proto
  · rw [ite_eq_left yes,ite_eq_left yes,Runs.read_iff]
    cases h.allocate (raw ops.proto)
    exact Runs.write_iff.trans (initClone_iff ok _ p f)
  rw [ite_eq_right yes,ite_eq_right yes]
  exact Implements.blocked _

def construct (m : Methods S) (ops : Ops S) (f : Text) (p : Objects.Value) :=
  next (OrdinaryAccess.get m.getter ops.ctor protoKey (.object ops.ctor) ops.fuel)
    (cloneAt m ops p f)

theorem construct_iff (ok : Models m ops) (f p) :
    Implements machine (construct m ops f p) (RegExpConstructor.construct ops f p) :=
  proceed (OrdinaryAccess.get_iff ok.getter ..) (cloneAt_iff ok p f)

def clone (m : Methods S) (ops : Ops S) (i : ObjectId) (f : Text) :=
  next (m.strings.regexp (.object i)) fun b =>
    next (select m ops i b) (construct m ops f)

theorem clone_iff (ok : Models m ops) (i f) :
    Implements machine (clone m ops i f) (fun h => RegExpConstructor.run ops h i f) := by
  intro h out t
  dsimp only
  rw [clone,RegExpConstructor.run]
  refine proceed (ok.strings.probe (.object i)) ?_
  intro b
  exact proceed (select_iff ok i b) (construct_iff ok f)

end JsProof.Flow.PatternConstruction

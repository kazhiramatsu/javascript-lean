import FlowClassRegExpInitialize

/-! Read @@match and constructor.prototype before allocating. The
    receiver of the prototype lookup is the actual constructor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PatternConstruction
open Objects
open RegExpConstructor (Ops raw zero ready protoKey)
open RegExpMatchAll (Matcher)
open Values (Text)
open ObjectEffect (Code next chain)
open Linear (machine effect sequence effect_of_implements)
open Effect (Implements)
variable {S : Type}

variable {m : Methods S} {ops : Ops S}

def allocate (m : Methods S) (ops : Ops S) (proto : ObjectId) (p f v : Objects.Value) :
    Code S Empty Empty Matcher :=
  if v = .object ops.proto then .read fun h =>
    let (i,t) := h.allocate (raw ops.proto)
    .write t (setup m ops proto i p f)
  else .blocked "constructor prototype changed"

theorem allocated (ok : Models m ops) (proto p f v) :
    Implements machine (allocate m ops proto p f v) (RegExpInputs.allocate ops proto p f v) := by
  intro h out t
  rw [allocate,RegExpInputs.allocate]
  by_cases eq : v = .object ops.proto
  · rw [ite_eq_left eq,ite_eq_left eq,Runs.read_iff]
    dsimp only
    rw [Runs.write_iff]
    exact initialized ok proto _ p f
  rw [ite_eq_right eq,ite_eq_right eq]
  exact Implements.blocked _

def enter (m : Methods S) (ops : Ops S) (proto : ObjectId) (p f : Objects.Value) (b : Bool) :
    Code S Empty Empty Matcher :=
  if RegExpInputs.allowed ops p b then
    next (OrdinaryAccess.get m.getter ops.ctor protoKey (.object ops.ctor) ops.fuel)
      (allocate m ops proto p f)
  else .blocked "requires a non-RegExp input without original source slots"

def invoke (m : Methods S) (ops : Ops S) (proto : ObjectId) (p f : Objects.Value) :
    Code S Empty Empty Matcher :=
  next (m.strings.regexp p) (enter m ops proto p f)

theorem invoke_iff (ok : Models m ops) (proto p f) :
    Implements machine (invoke m ops proto p f) (RegExpInputs.run ops proto p f) := by
  refine chain (ok.strings.probe p) (k := enter m ops proto p f)
    (g := fun b t => if RegExpInputs.allowed ops p b then
      Outcome.after (Objects.get ops.getter t ops.ctor protoKey (.object ops.ctor) ops.fuel)
        (RegExpInputs.allocate ops proto p f) else none) ?_
  intro b h out t
  dsimp only [enter]
  cases RegExpInputs.allowed ops p b
  · exact Implements.blocked _
  exact chain (OrdinaryAccess.get_iff ok.getter _ _ _ _) (allocated ok proto p f)

theorem trace_iff (ok : Models m ops) {proto p f h out t} :
    VM.Trace Linear.expansion (VM.start (invoke m ops proto p f) h) (VM.start (.done out) t) ↔
      RegExpInputs.Ran ops proto p f h (out,t) :=
  (Implements.trace (invoke_iff ok proto p f)).trans RegExpInputs.run_iff

theorem interrupted {A : Type} {proto p f e h t}
    (hit : Runs machine (invoke m ops proto p f) h (.throwValue e) t)
    (k : Matcher → Code S Empty Empty A) :
    Runs machine (next (invoke m ops proto p f) k) h (.throwValue e) t :=
  .bind hit .done

end JsProof.Flow.PatternConstruction

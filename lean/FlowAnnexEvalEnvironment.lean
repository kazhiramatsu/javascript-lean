import FlowAnnexEvalCells

/-!
The caller's mutable cells and the projected global object have different
creation and update rules. Global declarations preserve existing properties,
including restricted ones. A publication requires a writable data slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexEvalComposition
open Objects Flow.Linear
open GeneratorMeta (num str key)
open AnnexEval (V State Home Name Route Slot Literal Probe Command Block Test Source)
variable {p : AnnexEval.Program} {home : Home} {flag strict : Bool} {x : Name} {v : V}
  {i : ObjectId} {s t u : State} {b : Literal} {block : Block} {q : Probe} {cmd : Command}
  {cs xs ys : AnnexEval.Code} {names : List Name}
  {prior value : Option V} {route : Route}


abbrev Plan := Code State

def readOwn (x : String) : Code Object V :=
  .read fun g => match g.own (key x) with
    | some (.data value ..) => .done value
    | _ => .blocked "global data binding required"

theorem readOwn_eq (x : String) (g : Object) :
    effect (readOwn x) g = (AnnexEval.own g x).map fun v => (v,g) := by
  rw [readOwn,effect,AnnexEval.own]
  cases g.own (key x) with
  | none => rfl
  | some d => cases d <;> rfl

def readGlobal (x : String) := globals.lift id (readOwn x)

theorem readGlobal_eq (x : String) (s : State) :
    effect (readGlobal x) s = (AnnexEval.own s.globals x).map fun v => (v,s) := by
  rw [readGlobal,lift_eq,readOwn_eq]
  change ((AnnexEval.own s.globals x).map _).map _ = _
  cases AnnexEval.own s.globals x <;> rfl

def get (home : Home) (x : Name) : Plan V :=
  match home with
  | .global => readGlobal x.spelling
  | .caller => .read fun s => fetch (s.locals.read x) .done

theorem get_eq (home : Home) (x : Name) (s : State) :
    effect (get home x) s = (AnnexEval.get s home x).map fun v => (v,s) := by
  cases home with
  | global => exact readGlobal_eq ..
  | caller => rw [get,effect,AnnexEval.get]; cases s.locals.read x <;> rfl

def ensure (home : Home) (flag : Bool) (x : Name) : Plan Unit :=
  match home with
  | .global => globals.lift id (declare (key x.spelling) flag)
  | .caller => .read fun s =>
    if (s.locals.read x).isSome then .done ()
    else .write {s with locals := s.locals.set x .undef} (.done ())

theorem ensure_eq (home : Home) (flag : Bool) (x : Name) (s : State) :
    store (ensure home flag x) s = AnnexEval.ensure home flag x s := by
  cases home with
  | global =>
    rw [ensure,lift_store,declare_eq,AnnexEval.ensure]
    dsimp only [globals,projection]
    cases LexicalDynamic.declare s.globals (key x.spelling) flag <;> rfl
  | caller =>
    rw [ensure,store_read,AnnexEval.ensure]
    split <;> rfl

def write (home : Home) (x : Name) (v : V) : Plan Unit :=
  match home with
  | .global => globals.lift id (overwrite x.spelling v)
  | .caller => .read fun s =>
    insist (s.locals.read x).isSome <| .write {s with locals := s.locals.set x v} (.done ())

theorem write_eq (home : Home) (x : Name) (v : V) (s : State) :
    store (write home x v) s = AnnexEval.write home x v s := by
  cases home with
  | global =>
    rw [write,lift_store,overwrite_eq,AnnexEval.write]
    dsimp only [globals,projection]
    cases AnnexEval.overwrite s.globals x.spelling v <;> rfl
  | caller =>
    rw [write,store_read,AnnexEval.write,store_test];rfl

theorem write_iff : Trace (write home x v) s () t ↔ AnnexEval.write home x v s = some t := by
  rw [Trace,store_trace,write_eq]

theorem ensured {old : V} (present : AnnexEval.get s home x = some old) (flag : Bool) :
    Trace (ensure home flag x) s () s := by
  rw [Trace,store_trace,ensure_eq];exact AnnexEval.ensure_existing present flag

theorem local_written (done : Trace (write .caller x v) s () t) :
    AnnexEval.get t .caller x = some v ∧ t.globals = s.globals :=
  AnnexEval.local_written (write_iff.mp done)

theorem global_written (done : Trace (write .global x v) s () t) :
    AnnexEval.get t .global x = some v ∧
    ∃ old e c, s.globals.own (key x.spelling) = some (.data old true e c) ∧
      t.globals.own (key x.spelling) = some (.data v true e c) ∧ t.locals = s.locals :=
  AnnexEval.global_written (write_iff.mp done)

end JsProof.Test262.AnnexEvalComposition

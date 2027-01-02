import FlowForOfScopeSum
import Test262ForOfScopeProgram

/-!
Probe a temporal dead zone, collect fresh loop bindings, destructure an
item or reuse an outer var. The empty form executes no body statement.
An assignment after the line terminator runs in the restored environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfScopeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ForOf.Lexical (Address Closure Memory Environment Answer Atom Body Slot globals temporary num)
variable {h t : Memory} {env : Environment} {imm : Bool} {xs ys : List Atom}
  {f : Closure} {fs : List Closure} {answer : Answer}
open ForOf.Lexical (Table Totals)
open ForOf.Lexical (Action EmptyResult)


open ForOf.Lexical (atIndex bindNext collect select undefinedText emptyLoop)

def register (c : Closure) : Code Table Unit :=
  .read fun t => (isolate () (find 0 t)).bind fun found =>
    .write (((if found.1.isNone then 0 else 1),c)::t) (.done ())

theorem register_eq (c : Closure) (t : Table) :
    effect (register c) t = some ((),bindNext t c) := by
  rw [register,effect,sequence,isolate_eq,Query.result,find_eq]
  rfl

theorem register_all (fs : List Closure) (t : Table) :
    effect (Flow.Series.compile register fs) t = some ((),fs.foldl bindNext t) := by
  induction fs generalizing t with
  | nil => rfl
  | cons f fs ih =>
    rw [Flow.Series.compile,sequence,register_eq]
    exact ih _

def boundary (outer a b : Atom) : Query.Op (List Answer) :=
  (isolate {outside := .initialized outer} (frames globals false [a,b])).bind fun saved =>
  (isolate [] (Flow.Series.compile register saved.1)).bind fun table =>
  (call saved.2 table.2 0).bind fun first =>
  (call saved.2 table.2 1).bind fun second => .done [first,second]

theorem boundary_eq (outer a b : Atom) :
    Query.eval (boundary outer a b) = ForOf.Lexical.select outer a b := by
  rw [boundary,Query.bind,Query.run,frames_eq]
  dsimp only [Bind.bind,Option.bind,Prod.swap]
  rw [Query.bind,Query.run,register_all]
  dsimp only [Bind.bind,Option.bind]
  rw [Query.bind,call_eq,ForOf.Lexical.select]
  apply continue_eq
  intro first
  rw [Query.bind,call_eq];rfl

def pattern (v : Atom) : Query.Op (List Answer) :=
  (isolate {outside := .tdz} (enter [] false v)).bind fun localPair =>
  (late localPair.2 (LexicalMemory.load localPair.1)).bind fun result =>
  (LexicalInitComposition.resolve ([] : Environment)).bind fun
    | none => .done [.normal undefinedText,result]
    | some _ => .blocked "x still in scope"

theorem pattern_eq (v : Atom) :
    Query.eval (pattern v) = ForOf.Lexical.destructured v := rfl

abbrev varMemory : Memory := {outside := .initialized .undef}

def hoisted (xs : List Atom) : Query.Op (List Answer) :=
  (isolate varMemory (writes xs)).bind fun result =>
    (late result.2 (LexicalMemory.load globals)).bind fun a => .done [a,.normal (num 1)]

theorem hoisted_eq (xs : List Atom) :
    Query.eval (hoisted xs) = ForOf.Lexical.readVar xs := by
  rw [hoisted,Query.bind,Query.run,writes_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [Query.bind,late_read]
  rfl

def compare : Action → Query.Op (List Answer)
  | .tdz _ old =>
    (late {outside := .initialized old} (LexicalMemory.load (temporary globals true))).bind
      fun got => .done [got]
  | .counter fixed a b c => counter fixed a b c
  | .boundary outer a b => boundary outer a b
  | .pattern v => pattern v
  | .varWrites values => hoisted values

theorem compare_iff {a : Action} {vs : List Answer} :
    Trace (compare a) () vs () ↔ a.observe = some vs := by
  rw [Trace,Query.trace]
  cases a with
  | tdz | pattern => rfl
  | counter => rw [compare,counter_eq];rfl
  | boundary => rw [compare,boundary_eq];rfl
  | varWrites => rw [compare,hoisted_eq];rfl

def after (body : Atom → Code Memory Unit) (trailing : Option Atom) : Code Memory EmptyResult :=
  (Flow.Series.compile body []).bind fun _ =>
    let visit := match trailing with
      | none => Flow.Plan.done ()
      | some x => write x
    visit.bind fun _ => (LexicalMemory.load globals).bind fun value =>
      .done ⟨0,value,trailing.getD .undef⟩

theorem after_eq (body : Atom → Code Memory Unit) (trailing : Option Atom) :
    effect (after body trailing) varMemory =
      (emptyLoop trailing).map fun r => (r,varMemory.outerWrite (trailing.getD .undef)) := by
  cases trailing <;> rfl

end JsProof.Test262.ForOfScopeComposition

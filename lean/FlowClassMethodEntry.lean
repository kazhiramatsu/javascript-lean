import FlowClassOrdinaryReference
import FlowClassLinearScope
import FlowClassLinearFallback
import Test262SuperMethodScope

/-! Method installation links the function to its home object.
    Entry checks the method on both home and receiver and looks for
    the nearest environment supplying a this binding. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperMethod.MethodFlow
open Values (Text)
open Objects (ObjectId Object)
open GeneratorMeta (V key str)
open ObjectBox (World State)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Flow.Effect (Implements)
open Objects.Compound.Property (Hooks)

abbrev Code := Flow.Linear.Code World
abbrev Answer := Objects.Completion V
abbrev Dispatcher := Flow.OrdinaryAccess.Dispatcher State Empty Empty

def make (o : Object) : Code ObjectId :=
  emit fun h => h.allocate o

def layout (base : Option Layout) : Code Layout :=
  emit fun h => declare h base

def installMethod (host : Host) (home : ObjectId) : Code ObjectId :=
  .read fun h => fetch (h.node home) fun o =>
    (make (ObjectBox.functionObject 0)).bind fun fn =>
      .read fun t =>
        let enum := match host with | .literal => true | .cls => false
        .write (t.setNode home (o.put (key "method") (.data (.object fn) true enum true)))
          (.done fn)

theorem install_effect (host home h) :
    effect (installMethod host home) h = install host h home := by
  unfold installMethod install
  rw [effect]
  cases h.node home <;> rfl

def entry (strict : Bool) (home self fn : ObjectId) : Code Scope :=
  .read fun h =>
  insist (decide (ObjectBox.read h home (key "method") = some (.object fn))) <|
  insist (decide (ObjectBox.read h self (key "method") = some (.object fn))) <|
  insist (decide (h.node fn = some (ObjectBox.functionObject 0))) <|
  .done ⟨home,self,strict⟩

theorem entry_effect (strict home self fn h) :
    effect (entry strict home self fn) h =
      (enter strict h home self fn).map (fun s => (s,h)) := by
  rw [entry,effect,enter]
  generalize decide (ObjectBox.read h home (key "method") = some (.object fn)) = a
  generalize decide (ObjectBox.read h self (key "method") = some (.object fn)) = b
  generalize decide (h.node fn = some (ObjectBox.functionObject 0)) = c
  cases a <;> cases b <;> cases c <;> rfl

def lexical : List Environment → Code Scope
  | [] | .ordinary::_ => .blocked "not in a method"
  | .method s::_ => .done s
  | .eval::rest | .arrow::rest => .read fun _ => lexical rest

theorem lexical_effect (env h) :
    effect (lexical env) h = (seek env).map (fun s => (s,h)) := by
  induction env with
  | nil => rfl
  | cons e _ ih => cases e <;> first | rfl | exact ih

def noCalls : Dispatcher := fun _ _ _ => .done (.throwValue .undef)

theorem no_calls : Flow.OrdinaryAccess.Dispatches machine noCalls plain.calls :=
  fun _ _ _ => Flow.Effect.Implements.done _

def read (ops : Hooks State) (fire : Dispatcher) (s : Scope) (n : Name) : Code Answer :=
  Flow.OrdinaryReference.evaluate ops fire s.home
    (.done (.normal (.object s.self))) (.done (.normal (.primitive (.text n.text))))

theorem read_effect {ops : Hooks State} {fire : Dispatcher}
    (ok : Flow.OrdinaryAccess.Dispatches machine fire ops.calls) (s n h) :
    effect (read ops fire s n) h = Objects.SuperRef.evaluate ops s.home s.receiver n.index h :=
  effect_of_implements (Flow.OrdinaryReference.evaluate_iff s.home ok
    (Flow.Effect.Implements.done _) (Flow.Effect.Implements.done _)) h

end JsProof.Test262.SuperMethod.MethodFlow

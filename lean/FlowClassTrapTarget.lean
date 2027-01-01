import FlowClassLinearScope
import FlowLinearIsolate
import FlowClassSeries
import FlowClassInspect
import Test262ProxyEffects

/-! Separate the ordinary target store from the proxy's other state.
    The same edit sequence can run on a private temporary object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ProxyEffects.EffectsFlow
open Objects
open GeneratorMeta (V key str num flag)
open Values (Text)
open Flow.Linear (effect machine sequence fetch insist isolate)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)

abbrev Code := Flow.Linear.Code World
abbrev TargetCode := Flow.Linear.Code Object

def target : Flow.Linear.Cell World Object where
  get s := s.target
  put s o := {s with target := o}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def fields : List (Key × V) → TargetCode Unit
  | [] => .done ()
  | (k,v)::rest => .read fun o => .write (o.put k (.fresh v)) (fields rest)

theorem fields_effect (fs o) : effect (fields fs) o =
    some ((),fs.foldl (fun t pair => t.put pair.1 (.fresh pair.2)) o) := by
  induction fs generalizing o with
  | nil => rfl
  | cons p fs ih => cases p; exact ih _

def start : Target → TargetCode Unit
  | .callable _ => .write {} (.done ())
  | .ordinary bare ps =>
    .write {prototype := if bare then none else some 0} (fields ps)

theorem start_effect (t o) : effect (start t) o = some ((),t.start) := by
  cases t with
  | callable => rfl
  | ordinary bare ps => exact fields_effect ps _

def modify : Change → TargetCode Unit
  | .prevent => .read fun o => .write {o with extensible := false} (.done ())
  | .define k d =>
    .read fun o =>
    insist (!d.accessor || (o.own k).isNone) <|
    fetch (Properties.validate o.extensible (o.own k) d) fun bound =>
    .write (o.put k bound) (.done ())

theorem modify_effect (c o) :
    effect (modify c) o = (edit o c).map receipt := by
  cases c with
  | prevent => rfl
  | define k d =>
    rw [modify,effect,edit,ProxyOrigin.editTarget]
    cases !d.accessor || (o.own k).isNone with
    | false => rfl
    | true => cases Properties.validate o.extensible (o.own k) d <;> rfl

def changes := Flow.Series.compile modify

theorem changes_effect (cs o) :
    effect (changes cs) o = (update o cs).map receipt :=
  Flow.Linear.Commands.series (run := edit) (walk := update)
    modify_effect (fun _ => rfl) (fun _ _ _ => rfl) _ _

def construct (t : Target) (cs : List Change) : TargetCode Unit :=
  (start t).bind fun _ => changes cs

theorem constructed (t cs o) :
    effect (construct t cs) o = (update t.start cs).map receipt := by
  rw [construct,sequence,start_effect]
  exact changes_effect cs _

def change (cs : List Change) : Code Unit := target.embed (changes cs)

theorem changed (cs s) :
    effect (change cs) s = (s.change cs).map receipt := by
  rw [change,Flow.Linear.Cell.embedded,changes_effect,World.change]
  dsimp only [target]
  cases update s.target cs <;> rfl

def initial (p : Plan) (strict : Bool) : World := {strict, plan := p, target := {}}

def prepare (p : Plan) : Code Unit := target.embed (construct p.target p.initial)

theorem prepared (p strict) :
    effect (prepare p) (initial p strict) = (p.start strict).map receipt := by
  rw [prepare,Flow.Linear.Cell.embedded,constructed,Plan.start]
  cases update p.target.start p.initial <;> rfl

end JsProof.Test262.ProxyEffects.EffectsFlow

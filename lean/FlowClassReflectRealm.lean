import FlowClassReflectTrap
import FlowClassLinearFallback
import FlowClassLinearScope
import FlowClassCommandAfter
import FlowClassInspectThen
import FlowClassEvents
import Test262ReflectAbrupt

/-! Allocate each function, handler and proxy separately. A new
    binding becomes visible only after the initializer has run. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10500
namespace JsProof.Test262.ReflectAbrupt.AbruptFlow
open Objects
open Objects.Reflection (Action Method)
open Flow.Linear (effect sequence fetch insist emit machine effect_of_implements)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate

abbrev Code := Flow.Linear.Code Store
abbrev Status := Objects.Completion V

def find (x : String) : Code ObjectId :=
  .read fun h => fetch (h.extra.locals.lookup x) fun i =>
    insist (ordinary h i) (.done i)

theorem found_local (x h) : Reads h (find x) (localObject h x) := by
  rw [find,Reads,effect,localObject]
  apply Reads.fetch
  intro i
  apply Reads.insist
  rfl

def add (o : Object) : Code ObjectId := emit fun h => h.allocate o

def newObject : Seed → Code ObjectId
  | .empty => add empty
  | .inheritFrom x => (find x).bind fun i => add {prototype := some i}
  | .raisingKey => (emit closure).bind fun f =>
    add (empty.put Conversion.toStringKey (.fresh (.object f)))
  | .proxy x trap => (find x).bind fun target =>
    (emit closure).bind fun f =>
    (add (empty.put (Reflection.Trap.event trap) (.fresh (.object f)))).bind fun handler =>
    (add {}).bind fun id =>
    .read fun s =>
    .write {s with extra.links := (id,(target,handler)) :: s.extra.links} (.done id)

theorem seeded (spec h) : effect (newObject spec) h = seed h spec := by
  cases spec with
  | inheritFrom x | proxy x =>
    rw [newObject,seed]
    apply (found_local x h).then_do
    exact fun _ => rfl
  | _ => rfl

def declare (x : String) (spec : Seed) : Code Unit :=
  .read fun h =>
  insist (h.extra.locals.lookup x).isNone <|
  (newObject spec).bind fun i =>
  .read fun t => .write {t with extra.locals := (x,i) :: t.extra.locals} (.done ())

theorem declared (x spec h) :
    effect (declare x spec) h = (make h x spec).map receipt := by
  rw [declare,effect,make]
  apply allow
  intro _
  apply value (seeded spec h)
  exact fun _ _ => rfl

def accessor (x : String) (k : Values.Text) (setter : Bool) : Code Unit :=
  (find x).bind fun i => (emit closure).bind fun f =>
  .read fun t => fetch (t.node i) fun o =>
  fetch (Objects.Properties.define o (.string k) (field setter f)) fun u =>
    .write (t.setNode i u) (.done ())

theorem accessor_effect (x k setter h) :
    effect (accessor x k setter) h = (define h x k setter).map receipt := by
  rw [accessor,define]
  apply after (found_local x h)
  intro i
  rw [sequence,Flow.Linear.emit_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
  apply found
  intro o
  apply found
  exact fun _ => rfl

def arg : Argument → Code V
  | .literal d => .done (.primitive d)
  | .symbol => emit fun h =>
    (.symbol h.extra.symbols,{h with extra.symbols := h.extra.symbols+1})
  | .empty => (add empty).bind fun i => .done (.object i)
  | .name x => .read fun h => fetch (h.extra.locals.lookup x) fun i => .done (.object i)

theorem arg_effect (a h) : effect (arg a) h = argument h a := by
  cases a with
  | name x =>
    rw [arg,effect,argument]
    cases h.extra.locals.lookup x <;> rfl
  | _ => rfl

theorem args_effect (args h) :
    effect (Flow.Events.compile arg args) h = evaluate h args := by
  induction args generalizing h with
  | nil => rfl
  | cons a rest ih =>
    rw [Flow.Events.compile,sequence,arg_effect,evaluate]
    cases argument h a with
    | none => rfl
    | some pair =>
      rcases pair with ⟨v,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,ih]
      cases evaluate t rest <;> rfl

end JsProof.Test262.ReflectAbrupt.AbruptFlow

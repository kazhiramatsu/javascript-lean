import FlowClassTailCheck

/-! Take the ordered snapshot once. Recheck visibility of the
    current key at every iteration after assigning the loop binding. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectCreateTail.TailFlow
open Values (Text)
open Objects
open GeneratorMeta (V key str flag num)
open ObjectCreate (World address evaluate assign hooks postInc record quietChain)
open ObjectCreate.CreateFlow (Code)
open Flow.Linear (effect machine sequence fetch insist isolate effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

def collect (o : Object) : List Key → Code (List Text)
  | [] => .done []
  | k::ks =>
    .read fun _ =>
    let ok := Creation.visible o k
    (collect o ks).bind fun tail =>
    .done (if ok then match nameOf k with
      | some name => name::tail
      | none => tail
    else tail)

theorem collected (o ks h) :
    effect (collect o ks) h = some ((ks.filter (Creation.visible o)).filterMap nameOf,h) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [collect,effect,sequence,ih,List.filter_cons]
    cases Creation.visible o k with
    | false => rfl
    | true => cases k <;> rfl

def visit (x : String) (src : ObjectId) (body : Loop) (i : Nat) (name : Text) : Code Unit :=
  (ObjectCreate.CreateFlow.update x (.primitive (.text name))).bind fun _ =>
  .read fun h =>
  fetch (h.node src) fun obj =>
  insist (Creation.visible obj (.string name)) <|
  match body with
  | .save buf => save src buf name
  | .compare buf index expected => check src buf index expected i name

theorem visit_effect (x src body i name h) :
    effect (visit x src body i name) h = (iteration h x src body i name).map receipt := by
  rw [visit.eq_def,iteration.eq_def]
  apply Flow.Linear.Framed.then_heap (ObjectCreate.CreateFlow.updated x _ h)
  intro t
  rw [effect]
  apply found
  intro o
  apply allow
  intro _
  cases body with
  | save buf => exact save_effect src buf name t
  | compare buf index expected => exact check_effect src buf index expected i name t

def traverse (x : String) (src : ObjectId) (body : Loop) : Nat → List Text → Code Unit
  | _,[] => .done ()
  | i,s::ss => (visit x src body i s).bind fun _ => traverse x src body (i+1) ss

theorem walk_effect (x src body i ss h) :
    effect (traverse x src body i ss) h = (walk h x src body i ss).map receipt := by
  induction ss generalizing h i with
  | nil => rfl
  | cons s ss ih =>
    rw [traverse,walk]
    apply Flow.Linear.Framed.then_heap (visit_effect x src body i s h)
    exact fun t => ih _ t

theorem traversed {x src body i ss h t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (traverse x src body i ss) h)
      (Flow.VM.start (.done ()) t) ↔ Traversal x src body h i ss t :=
  (Flow.Linear.Commands.trace (walk_effect x src body i ss h)).trans walk_iff

def enumerate (x source : String) (body : Loop) : Code Unit :=
  (ObjectCreate.CreateFlow.base (.slot source)).bind fun i =>
  .read fun h =>
  fetch (h.node i) fun o =>
  insist (acceptedSource h i o body) <|
  (ObjectCreate.CreateFlow.quietParents h.nodes.length o.prototype).bind fun quiet =>
  insist quiet <|
  (Flow.PrototypeGraph.contains i ObjectBox.Brand.ordinary.prototype).bind fun valid =>
  insist valid <|
  (collect o o.ownKeys).bind fun names => traverse x i body 0 names

theorem enumerated (x source body h) :
    effect (enumerate x source body) h = (loop h x source body).map receipt := by
  rw [enumerate,loop]
  apply after (ObjectCreate.CreateFlow.base_effect (.slot source) h)
  intro i
  rw [effect]
  apply found
  intro o
  apply allow
  intro _
  apply observed (ObjectCreate.CreateFlow.quiet_effect _ _ _)
  apply allow
  intro _
  apply after (Flow.PrototypeGraph.contains_effect i ObjectBox.Brand.ordinary.prototype h)
  intro valid
  apply allow
  intro _
  apply observed (collected o o.ownKeys h)
  exact walk_effect _ _ _ _ _ _

end JsProof.Test262.ObjectCreateTail.TailFlow

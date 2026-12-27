import Test262HeritageConstruct

/-!
A construction evaluates its argument before entering the constructor.
Validate the actual class links after argument evaluation, retaining
any allocations even when the constructor throws.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Heritage
open Values Objects Classes

def bodyFor (w : World) (name : String) : Option (Installed × Body) := do
  let cls ← Classes.lookup name w.heap.extra.classes
  let body ← Classes.lookup name w.bodies
  return (cls,body)

def linked (w : World) (cls : Installed) : Bool :=
  decide (fromConstructor w.heap cls.ctor = some cls.proto) &&
  decide (fromConstructor w.heap w.root.ctor = some w.root.proto) &&
  decide ((w.heap.node cls.proto).bind Object.prototype = some w.root.proto)

theorem links_valid {w cls} (ok : linked w cls = true) :
    fromConstructor w.heap cls.ctor = some cls.proto ∧
    fromConstructor w.heap w.root.ctor = some w.root.proto ∧
    ∃ o, w.heap.node cls.proto = some o ∧ o.prototype = some w.root.proto := by
  rw [linked,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨of_decide_eq_true ok.1.1,of_decide_eq_true ok.1.2,?_⟩
  have next := of_decide_eq_true ok.2
  cases hit : w.heap.node cls.proto with
  | none => rw [hit] at next; cases next
  | some obj =>
    rw [hit] at next
    exact ⟨obj,rfl,next⟩

def attempt (w : World) (name : String) (arg : Arg) : Option (ResultOf ObjectId) := do
  let (cls,body) ← bodyFor w name
  let (input,next) ← evalArg w arg
  if linked next cls then some (construct next cls.ctor input body) else none

theorem attempted {w name arg result} :
    attempt w name arg = some result ↔
      ∃ cls body input next, bodyFor w name = some (cls,body) ∧
        evalArg w arg = some (input,next) ∧ linked next cls = true ∧
        construct next cls.ctor input body = result := by
  constructor
  · intro ok
    rw [attempt] at ok
    cases found : bodyFor w name with
    | none => rw [found] at ok; cases ok
    | some pair =>
      obtain ⟨cls,body⟩ := pair
      rw [found] at ok
      change (do
        let (input,next) ← evalArg w arg
        if linked next cls then some (construct next cls.ctor input body) else none) = _ at ok
      cases actual : evalArg w arg with
      | none => rw [actual] at ok; cases ok
      | some pair =>
        obtain ⟨input,next⟩ := pair
        rw [actual] at ok
        change (if linked next cls then some (construct next cls.ctor input body) else none) =
          _ at ok
        split at ok
        · rename_i legal
          exact ⟨_,_,_,_,rfl,rfl,legal,Option.some.inj ok⟩
        · cases ok
  · rintro ⟨cls,body,input,next,found,actual,legal,done⟩
    rw [attempt,found]
    change (do
      let (input,next) ← evalArg w arg
      if linked next cls then some (construct next cls.ctor input body) else none) = _
    rw [actual]
    change (if linked next cls then some (construct next cls.ctor input body) else none) = _
    rw [ite_eq_left legal,done]

theorem constructed {w name arg id final} (ok : attempt w name arg = some (.ok id,final)) :
    ∃ cls body input next,
      bodyFor w name = some (cls,body) ∧ evalArg w arg = some (input,next) ∧
      fromConstructor next.heap cls.ctor = some cls.proto ∧
      fromConstructor next.heap next.root.ctor = some next.root.proto ∧
      next.heap.node id = none ∧ Reach final.heap id cls.proto ∧
      Reach final.heap id next.root.proto := by
  obtain ⟨cls,body,input,next,found,actual,legal,done⟩ := attempted.mp ok
  obtain ⟨child,parent,obj,hit,edge⟩ := links_valid legal
  exact ⟨_,_,_,_,found,actual,child,parent,successful_edges done child hit edge⟩

theorem missing_super {w name arg cls input next}
    (body : bodyFor w name = some (cls,.empty))
    (actual : evalArg w arg = some (input,next))
    (valid : linked next cls = true) :
    attempt w name arg = some (.error (.thrown .reference),next) :=
  attempted.mpr ⟨_,_,_,_,body,actual,valid,(uninitialized _ _ _).1⟩

def World.bind (w : World) (id : ObjectId) : Option String → Option World
  | none => some w
  | some name =>
    if w.fresh name then
      let extra := {w.heap.extra with locals := (name,id) :: w.heap.extra.locals}
      some {w with heap := {w.heap with extra}}
    else none

def checkInstance (w : World) (name target : String) : Option Bool := do
  let id ← Classes.lookup name w.heap.extra.locals
  let cls ← Classes.lookup target w.heap.extra.classes
  hasInstance w.heap id cls.ctor

theorem checked_path {w name target result} (ok : checkInstance w name target = some result) :
    ∃ id cls proto,
      Classes.lookup name w.heap.extra.locals = some id ∧
      Classes.lookup target w.heap.extra.classes = some cls ∧
      fromConstructor w.heap cls.ctor = some proto ∧
      (result = true ↔ Reach w.heap id proto) := by
  unfold checkInstance at ok
  cases item : Classes.lookup name w.heap.extra.locals with
  | none => rw [item] at ok; cases ok
  | some id =>
    rw [item] at ok
    change (do
      let cls ← Classes.lookup target w.heap.extra.classes
      hasInstance w.heap id cls.ctor) = _ at ok
    cases ctor : Classes.lookup target w.heap.extra.classes with
    | none => rw [ctor] at ok; cases ok
    | some cls =>
      rw [ctor] at ok
      change hasInstance w.heap id cls.ctor = some result at ok
      obtain ⟨proto,read,path⟩ := membership ok
      exact ⟨_,_,_,rfl,rfl,read,path⟩

end JsProof.Test262.Heritage

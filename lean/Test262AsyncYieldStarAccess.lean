import Test262AsyncYieldStarRealm

/-!
Each getter receives its original object. The next and abrupt methods receive one argument. A stored then method sees two resolving functions. Its return is undefined even though its resolve call delivers the separate result object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncYieldStar
open Objects (Calls)
abbrev Answer := Objects.Outcome Effects Val

def property (r : ResultObject) (done : Bool) (id : Nat) (h : Heap) : Answer :=
  if done then (.normal (.primitive (.flag r.done)),emit h (.get r.getDone id))
  else (.normal (textValue r.value),emit h (.get r.getValue id))

def thenGetter (result : ResultObject) (fn id : Nat) (h : Heap) : Answer :=
  match result.wrapper with
  | some w => (.normal (.object fn),emit h (.get w.sites.getter id))
  | none => (.typeError,h)

def symbolGetter (s : Setup) (active : Bool) (id : Nat) (h : Heap) : Answer :=
  match s.first with
  | .getters labels other =>
    if active then (.normal (.object 7),emit h (.get labels.getter id))
    else (.normal (if s.asyncMode then .undef else .primitive .null),emit h {name := other})
  | _ => (.typeError,h)

def getter (s : Setup) (id : Nat) (h : Heap) : Nat → Answer
  | 20 => symbolGetter s true id h
  | 21 => symbolGetter s false id h
  | 22 =>
    match s.first with
    | .method label _ => (.normal (.object 8),emit h {name := label})
    | _ => (.typeError,h)
  | 23 => (.normal (.object 9),emit h (.get s.labels.getter id))
  | 24 => thenGetter s.answer1 10 id h
  | 25 => thenGetter s.answer2 11 id h
  | 26 => property s.answer1 false id h
  | 27 => property s.answer1 true id h
  | 28 => property s.answer2 false id h
  | 29 => property s.answer2 true id h
  | _ => (.typeError,h)

def iteratorCall (s : Setup) (id : Nat) (args : List Val) (h : Heap) : Answer :=
  let next := match s.first with
    | .method .. => h
    | .getters labels _ => emit h (.call labels.call id args)
  (.normal (.object 1),next)

def methodCall (s : Setup) (id : Nat) (args : List Val) (h : Heap) : Answer :=
  let entry := emit h (.call s.labels.call id args)
  let i := h.extra.count + 1
  let reply := if s.asyncMode then (if i == 1 then 5 else 6) else (if i == 1 then 3 else 4)
  (.normal (.object reply), {entry with extra := {entry.extra with count := i}})

def resolutionArgs (index : Nat) : List Val := [.object (30+index),.object (31+index)]

def resolveCall (r : ResultObject) (index result id : Nat) (args : List Val) (h : Heap) : Answer :=
  match r.wrapper with
  | none => (.typeError,h)
  | some w =>
    let t := emit h (.call w.sites.call id args)
    if args = resolutionArgs index then (.normal .undef,publish t (30+index) result)
    else (.typeError,t)

def hooks (s : Setup) : Calls Effects := fun fn receiver args h =>
  match receiver with
  | .object id =>
    let t := called h fn id args
    match fn with
    | 7 => iteratorCall s id args t
    | 8 => (.normal (.object 2),t)
    | 9 => methodCall s id args t
    | 10 => resolveCall s.answer1 0 3 id args t
    | 11 => resolveCall s.answer2 2 4 id args t
    | _ => if args.isEmpty then getter s id t fn else (.typeError,t)
  | _ => (.typeError,h)

def read (s : Setup) (h : Heap) (id : Nat) (k : Objects.Key) : Option (Val × Heap) := do
  let (.normal v,t) ← Objects.get (hooks s) h id k (.object id) 2 | none
  return (v,t)

def call (s : Setup) (h : Heap) (fn id : Nat) (args : List Val) : Option (Val × Heap) := do
  let (.normal v,t) := hooks s fn (.object id) args h | none
  return (v,t)

def inspect (s : Setup) (h : Heap) (id : Nat) : Option (Reply × Heap) := do
  let (.primitive (.flag done),t) ← read s h id (key "done") | none
  let (.primitive (.text value),u) ← read s t id (key "value") | none
  return (⟨value,done⟩,u)

end JsProof.Test262.AsyncYieldStar

import Test262EntryArrayBuild

/-! The iterator is private to a single invocation of AddEntriesFromIterable.
The default values method and its next method share a cursor. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EntryArray
open Objects
open Objects.Iteration

def layout : Indexed.Layout := ⟨root,arrayProto⟩

def iterator (h : Store) (i : ObjectId) : Reply :=
  let (it,t) := h.allocate {prototype := some iteratorProto}
  (.normal (.object it),
    { t with extra := {t.extra with cursor := some (Indexed.start h i .value).cursor,
                                     instanceId := some it} })

def advance (h : Store) (i : ObjectId) : Option Reply := do
  guard (decide (h.extra.instanceId = some i))
  let cursor ← h.extra.cursor
  let (result,w) ← Indexed.resume25 layout ⟨h,cursor⟩
  return (.normal (.object result),{w.heap with extra :=
    { w.heap.extra with cursor := some w.cursor }})

theorem advanced (ok : advance h i = some out) :
    h.extra.instanceId = some i ∧ ∃ cursor id w, h.extra.cursor = some cursor ∧
      Indexed.Step (Indexed.plain layout) ⟨h,cursor⟩ (id,w) ∧
      out = (.normal (.object id),{w.heap with extra :=
        {w.heap.extra with cursor := some w.cursor}}) := by
  obtain ⟨self,ok⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨cursor,started,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨id,w⟩,step,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨of_decide_eq_true self,cursor,id,w,started,Indexed.pure_step.mp step,rfl⟩

def callable (_ : Store) (f : ObjectId) :=
  f == valuesId || f == nextId || f == converter || f == forbidden || f == apiId

def hintCall (init : Init) (h : Store) (i : ObjectId) : List V → Reply
  | [.primitive (.text text)] => match init with
    | .hint _ expected name =>
      if i == landing && decide (text = expected) then
        (.normal (.primitive (.text name)),
          {h with extra := {h.extra with converted := h.extra.converted + 1}})
      else unsupported h
    | _ => unsupported h
  | _ => unsupported h

def invoke (init : Init) : Calls State := fun f receiver args h =>
  match receiver with
  | .object i =>
    if f == converter then hintCall init h i args
    else match args with
      | [] =>
        if f == valuesId then iterator h i
        else if f == nextId then (advance h i).getD (unsupported h)
        else unsupported h
      | _ => unsupported h
  | _ => unsupported h

theorem blocked_accessor (init : Init) (h : Store) (i : ObjectId) :
    (invoke init forbidden (.object i) [] h).2.extra.invalid = true := rfl

end JsProof.Test262.EntryArray

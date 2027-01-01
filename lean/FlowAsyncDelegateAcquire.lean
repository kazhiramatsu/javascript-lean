import FlowAsyncDelegateStore

/-! GetIterator splits the async lookup, nullish fallback, method
    call, next lookup and the first next(undefined). The iterator and
    the next method see their original receivers. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncDelegateComposition
open AsyncDelegate

variable {sys : System} {s : Machine} {xs : List Step} {w : World}

def field (q : Setup) (k : Site) : Code Reply := load fun h => read q h k

def invoke (q : Setup) (receiver : Nat) (args : List Objects.Value) (m : Reply) : Code Reply :=
  load fun h => some (callReply q receiver args h m)

def next (q : Setup) : Code Reply :=
  (field q .next).bind (invoke q 1 [.undef])

theorem next_exact (q : Setup) : Models sys (next q) (takeNext q) := by
  unfold next field invoke
  exact Models.bind (g:=fun m h => some (callReply q 1 [.undef] h m)) (loaded _) (fun _ => loaded _)

def iterator (q : Setup) (asyncPath : Bool) (r : Reply) : Code Reply :=
  match r with
  | .normal (.object 1) =>
    if asyncPath then next q else .blocked "unsupported synchronous iterator object"
  | _ => load fun h => iteratorResult q asyncPath h r

theorem iterator_exact (q : Setup) (asyncPath : Bool) (r : Reply) :
    Models sys (iterator q asyncPath r) (fun h => iteratorResult q asyncPath h r) := by
  unfold iterator
  split
  · cases asyncPath with
    | true => exact next_exact q
    | false =>
      intro h s xs a w
      constructor
      · intro run; cases run
      · rintro ⟨_,bad,_⟩; cases bad
  · exact loaded _

def method (q : Setup) (asyncPath : Bool) (m : Reply) : Code Reply :=
  (invoke q 0 [] m).bind (iterator q asyncPath)

theorem method_exact (q : Setup) (asyncPath : Bool) (m : Reply) :
    Models sys (method q asyncPath m) (fun h => fromMethod q asyncPath h m) := by
  unfold method invoke
  exact Models.bind (g:=fun r h => iteratorResult q asyncPath h r) (loaded _) (iterator_exact q asyncPath)

def sync (q : Setup) : Code Reply := (field q .synchronous).bind (method q false)

theorem sync_exact (q : Setup) : Models sys (sync q) (fallback q) := by
  unfold sync field
  exact Models.bind (g:=fun m h => fromMethod q false h m) (loaded _) (method_exact q false)

def obtainIterator (q : Setup) : Code Reply :=
  (field q .asynchronous).bind fun m =>
    if missing m then sync q else method q true m

theorem iteratorLookup (q : Setup) : Models sys (obtainIterator q) (acquire q) := by
  unfold obtainIterator field
  apply Models.bind (g:=fun m h => if missing m then fallback q h else fromMethod q true h m)
    (loaded _)
  intro m
  cases missing m with
  | true => exact sync_exact q
  | false => exact method_exact q true m

def begin (q : Setup) : Code Motion :=
  (obtainIterator q).bind fun r => load fun h => prepare q h r

theorem started (q : Setup) {mode : Motion} :
    Flow.Runs sys (begin q) ⟨initial q,s,xs⟩ mode w ↔
      ∃ heap, start q = some (mode,heap) ∧ w = ⟨heap,s,xs⟩ :=
  Models.bind (g:=fun r h => prepare q h r) (next:=fun r => load fun h => prepare q h r)
    (iteratorLookup (sys:=sys) q) (fun _ => loaded _)

end JsProof.Test262.AsyncDelegateComposition

#print axioms JsProof.Test262.AsyncDelegateComposition.next_exact
#print axioms JsProof.Test262.AsyncDelegateComposition.iterator_exact
#print axioms JsProof.Test262.AsyncDelegateComposition.method_exact
#print axioms JsProof.Test262.AsyncDelegateComposition.sync_exact
#print axioms JsProof.Test262.AsyncDelegateComposition.iteratorLookup
#print axioms JsProof.Test262.AsyncDelegateComposition.started

import Test262RegExpNewMatcherCreate

/-! Invoke on the fresh RegExp always performs a new property
read. The trace separates undefined at the GetMethod site from
undefined at a direct call site. The former starts construction.
Only the latter raises a TypeError. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpNewMatcher
open Objects
open Values (Text)
open StringScripts (World)
open RegExpIterator (Pattern)
open StringFlags (Realm prototype matchingKey)
open RegExpDisplay.Syntax (Grammar Printed Valid display)
open StringMatchCreation (call save)
open StringFlags (create)

inductive Target where
  | deleted
  | handler (fn result : ObjectId)

def Target.expected : Target → Objects.Value
  | .deleted => .undef
  | .handler fn _ => .object fn

def Target.invoke (x : Target) (i : ObjectId) (s : Text) (h : World) :
    Option (Outcome StringScripts.State Objects.Value) :=
  match x with
  | .deleted => some (.typeError,h)
  | .handler _ obj => call (.returns obj) (save h (.primitive (.text s))) (.object i)
      [.primitive (.text s)]

inductive Called (i : ObjectId) (s : Text) (h : World) :
    Target → Outcome StringScripts.State Objects.Value → Prop where
  | error : StringFlags.callable h .undef = false → Called i s h .deleted (.typeError,h)
  | counted :
    call (.returns obj) (save h (.primitive (.text s))) (.object i)
      [.primitive (.text s)] = some (.normal (.object obj),t) →
    t.extra.read "arg" = some (.primitive (.text s)) →
    t.extra.count "count" = h.extra.count "count" + 1 →
    Called i s h (.handler fn obj) (.normal (.object obj),t)

theorem called (ok : Target.invoke x i s h = some out) : Called i s h x out := by
  cases x with
  | deleted => cases ok;exact .error rfl
  | handler fn obj =>
    unfold Target.invoke at ok
    dsimp only at ok
    rw [call] at ok
    split at ok
    next yes =>
      cases ok
      have inc : call (.returns obj) (save h (.primitive (.text s))) (.object i)
          [.primitive (.text s)] = some (.normal (.object obj),StringMatchCreation.count
          (save h (.primitive (.text s)))) := by rw [call,ite_eq_left yes]
      exact .counted inc rfl (StringMatchCreation.increments inc).2
    next => cases ok

def execute (x : Target) (r : Realm) (i : ObjectId) (s : Text) (own : Objects.Value) :
    Option (Objects.Completion Objects.Value × Realm) := do
  guard (missing r i s own && received r i && (r.heap.node i).isSome)
  let (j,u) := create r [103]
  guard (data u.heap j matchingKey = some x.expected)
  let (c,h) ← x.invoke j s u.heap
  return (c,{u with heap := h})

def Executed (p : Pattern) (x : Target) (r : Realm) (i : ObjectId) (s : Text)
    (own : Objects.Value) (c : Objects.Completion Objects.Value) (t : Realm) :=
  Absent r i s ∧ StringFlags.read r.scope r.heap i matchingKey = some (.normal own,r.heap) ∧
  ∃ j u, Rebuilt r i p j u ∧
    StringFlags.read u.scope u.heap j matchingKey = some (.normal x.expected,u.heap) ∧
    Called j s u.heap x (c,t.heap) ∧ t.scope = u.scope

theorem executed (p : Pattern) (ok : execute x r i s own = some (c,t)) :
    Executed p x r i s own c t := by
  obtain ⟨_,ready,rest⟩ := Assign.bind_some_iff.mp ok
  have ready' : (missing r i s own && received r i && (r.heap.node i).isSome) = true := by
    unfold guard at ready
    split at ready
    next yes => exact yes
    next => cases ready
  obtain ⟨left,node⟩ := Bool.and_eq_true_iff.mp ready'
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp left
  have load := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp first).1).1
  have orig := of_decide_eq_true (Bool.and_eq_true_iff.mp load).2
  cases here : r.heap.node i with
  | none => rw [here] at node;cases node
  | some o =>
    obtain ⟨_,getter,next⟩ := Assign.bind_some_iff.mp rest
    unfold guard at getter
    split at getter
    next found =>
      obtain ⟨⟨ans,h⟩,invoked,done⟩ := Assign.bind_some_iff.mp next
      cases done
      exact ⟨absent first,read_data _ orig,_,_,rebuilt p second here,read_data _ found,
        called invoked,rfl⟩
    next => cases getter

end JsProof.Test262.RegExpNewMatcher

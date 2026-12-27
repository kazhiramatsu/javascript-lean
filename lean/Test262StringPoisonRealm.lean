import Test262StringFlags

/-! An object shared by the receiver and replacement arguments has
a callable toString that increments a private counter and throws a
specified primitive string. Calling an uncounted string thrower does
not increment that counter. Both are distinct from Test262Error. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringPoison
open Objects
open Values (Datum Text)
open StringScripts (State World)

structure Handler where
  tick : Bool
  reason : Text

structure Frame where
  realm : StringFlags.Realm := StringFlags.initial
  handlers : List (ObjectId × Handler) := []
  poison : Option ObjectId := none
  names : List (String × ObjectId) := []

def Frame.heap (s : Frame) := s.realm.heap
def Frame.put (s : Frame) (h : World) : Frame := {s with realm.heap := h}
def Frame.ref (s : Frame) (name : String) :=
  (s.names.find? (fun p => p.1 == name)).map Prod.snd

def handler (s : Frame) : Objects.Value → Option Handler
  | .object i => (s.handlers.find? (fun p => p.1 == i)).map Prod.snd
  | _ => none

def increment (h : World) := {h with extra.ticks := "poisoned" :: h.extra.ticks}
def resets (ticks : List String) := ticks.filter (fun s => s == "poisoned")
def reset (h : World) := {h with extra.ticks := resets h.extra.ticks}

theorem increments (h : World) :
    (increment h).extra.count "poisoned" = h.extra.count "poisoned" + 1 := rfl

theorem survives (h : World) :
    (reset h).extra.count "poisoned" = h.extra.count "poisoned" := by
  change ((resets h.extra.ticks).filter (· == "poisoned")).length =
    (h.extra.ticks.filter (· == "poisoned")).length
  generalize h.extra.ticks = ticks
  induction ticks with
  | nil => rfl
  | cons name rest ih =>
    unfold resets at *
    rw [List.filter_cons]
    split
    next yes =>
      rw [List.filter_cons,ite_eq_left yes]
      exact congrArg Nat.succ ih
    next => exact ih

def callable (s : Frame) (h : World) (v : Objects.Value) :=
  (handler s v).isSome || StringFlags.callable h v

def call (s : Frame) (h : World) (fn v : Objects.Value) (args : List Objects.Value) :
    Option (Outcome State Objects.Value) :=
  match handler s fn with
  | some b => some (.throwValue (.primitive (.text b.reason)),if b.tick then increment h else h)
  | none => StringScripts.call h fn v args

def ops (s : Frame) : Strings.Protocol.Ops State :=
  let base := StringFlags.ops s.realm.scope
  {base with
    strings.conversion.callable := callable s
    strings.conversion.call := call s}

theorem armed (known : handler s fn = some ⟨true,msg⟩) (h : World) (r : Objects.Value) :
    (ops s).strings.conversion.callable h fn = true ∧
    (ops s).strings.conversion.call h fn r [] =
      some (.throwValue (.primitive (.text msg)),increment h) ∧
    (increment h).extra.count "poisoned" = h.extra.count "poisoned" + 1 := by
  change callable s h fn = true ∧ call s h fn r [] = _ ∧ _
  rw [callable,call,known]
  exact ⟨rfl,rfl,increments h⟩

def monitor (s : Frame) : Bool :=
  match s.poison with
  | none => false
  | some i =>
    match StringScripts.lookup s.heap i Conversion.toStringKey with
    | some (.normal f,_) => match handler s f with
      | some ⟨true,_⟩ => decide (s.heap.extra.count "poisoned" = 0)
      | _ => false
    | _ => false

def Protected (s : Frame) : Prop :=
  s.heap.extra.count "poisoned" = 0 ∧
  ∃ i f msg, s.poison = some i ∧
    Get StringScripts.getter s.heap i Conversion.toStringKey (.object i) 3 (.normal f,s.heap) ∧
    (ops s).strings.conversion.callable s.heap f = true ∧
    (ops s).strings.conversion.call s.heap f (.object i) [] =
      some (.throwValue (.primitive (.text msg)),increment s.heap) ∧
    (increment s.heap).extra.count "poisoned" = s.heap.extra.count "poisoned" + 1

theorem protected_final (ok : monitor s = true) : Protected s := by
  rw [monitor] at ok
  split at ok
  next => cases ok
  next i eq =>
    split at ok
    next f t hit =>
      split at ok
      next msg present =>
        have read := StringScripts.lookup_iff.mp hit
        have stable : s.heap = t := by
          obtain ⟨_,_,prop⟩ := read
          generalize Option.map _ _ = d at prop
          cases prop <;> rfl
        subst t
        exact ⟨of_decide_eq_true ok,i,f,msg,eq,read,armed present s.heap (.object i)⟩
      next => cases ok
    next => cases ok

end JsProof.Test262.StringPoison

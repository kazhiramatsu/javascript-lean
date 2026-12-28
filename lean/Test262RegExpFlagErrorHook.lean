import Test262RegExpFlagErrorNew
import ObjectRegExpFlagError

/-! A conversion object has a genuine @@toPrimitive data method
and two poisoned fallback accessors. They have separate identities.
The method tests its actual argument by strict equality. Its custom
exception and a failed hint test allocate different error objects. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFlagError
open Objects
open StringScripts (World State proto)
open Values (Text)
open RegExpIterator (functionPrototype)

def fn := proto functionPrototype

structure Hook where
  object : ObjectId
  hint : Text

def Hook.method (c : Hook) := c.object + 1
def Hook.poison (c : Hook) (i : ObjectId) :=
  decide (i = c.object+2 ∨ i = c.object+3)

def Hook.data (c : Hook) := proto 0
  [(StringScripts.primitiveKey,.fresh (.object c.method)),
   (Conversion.toStringKey,.accessor (some (c.object+2)) none true true),
   (Conversion.valueOfKey,.accessor (some (c.object+3)) none true true)]

def conversion (h : World) (hint : Text) : Hook × World :=
  let c : Hook := ⟨h.nodes.length,hint⟩
  let t := (h.allocate c.data).2
  (c,(((t.allocate fn).2.allocate fn).2.allocate fn).2)

theorem hint_is_string :
    Conversion.Exotic.argument (some .string) = .primitive (.text (Assignments.ascii "string")) :=
  rfl

def Hook.invoke (c : Hook) (value : Objects.Value) (h : World) : Reply :=
  if value = .primitive (.text c.hint) then raise h else StringScripts.raiseError h

theorem selected {c : Hook} (hit : c.hint = Assignments.ascii "string") (h : World) :
    Hook.invoke c (Conversion.Exotic.argument (some .string)) h = raise h := by
  rw [Hook.invoke,hint_is_string,hit,ite_eq_left rfl]

theorem rejected {c : Hook} (miss : c.hint ≠ Assignments.ascii "string") (h : World) :
    Hook.invoke c (Conversion.Exotic.argument (some .string)) h = StringScripts.raiseError h := by
  rw [Hook.invoke,hint_is_string,ite_eq_right]
  intro same
  exact miss (Values.Datum.text.inj (Objects.Value.primitive.inj same)).symm

structure Context where
  id : ObjectId
  flags : ObjectId
  global : ObjectId
  unicode : ObjectId
  hook : Option Hook

def Context.poison (x : Context) (i : ObjectId) : Bool :=
  decide (i = x.global ∨ i = x.unicode) || x.hook.any (fun c => c.poison i)

def getter (x : Context) : Calls State := fun i self args h =>
  if i = x.flags ∧ self = .object x.id ∧ args = [] then
    match x.hook with
    | none => raise h
    | some c => (.normal (.object c.object),h)
  else if x.poison i then StringScripts.raiseError h else RegExpClosures.unsupported h

def callable (x : Context) (i : ObjectId) :=
  decide (i = x.flags) || x.poison i || x.hook.any (fun c => decide (i = c.method))

def call (x : Context) (h : World) (f self : Objects.Value) (args : List Objects.Value) :
    Option Reply := do
  let c ← x.hook
  guard (f = .object c.method ∧ self = .object c.object)
  let [v] := args | none
  return c.invoke v h

theorem called (hit : call x h f self args = some out) :
    ∃ c v, x.hook = some c ∧ f = .object c.method ∧ self = .object c.object ∧
      args = [v] ∧ out = c.invoke v h := by
  obtain ⟨c,found,more⟩ := Assign.bind_some_iff.mp hit
  cases good : (decide (f = .object c.method ∧ self = .object c.object)) with
  | false =>
    have no := of_decide_eq_false good
    simp only [guard,ite_eq_right no] at more
    cases more
  | true =>
    have yes := of_decide_eq_true good
    simp only [guard,ite_eq_left yes] at more
    obtain ⟨rfl,rfl⟩ := yes
    cases args with
    | nil => cases more
    | cons v vs =>
      cases vs with
      | nil => cases more;exact ⟨c,v,found,rfl,rfl,rfl,rfl⟩
      | cons => cases more

def hooks (x : Context) : Properties.Hooks State :=
  ⟨getter x,fun _ i => callable x i⟩

def ops (x : Context) : Objects.RegExpMatches.Ops State :=
  let base := RegExpMatches.ops none []
  let lib := {StringScripts.operations with
    conversion.get := fun h i k => Objects.get (getter x) h i k (.object i) 3
    conversion.callable := fun _ v => match v with
      | .object i => callable x i
      | _ => false
    conversion.call := call x}
  {base with exec.getter := getter x,exec.strings := lib}

end JsProof.Test262.RegExpFlagError

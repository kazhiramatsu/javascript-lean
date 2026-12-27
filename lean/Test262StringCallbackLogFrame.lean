import ObjectStringCallbackRest
import ObjectStringCallbackPush
import Test262StringCallbackRealm

/-! calls.push([this, ...args]) in the pristine realm. The log length
is cached separately and checked against its actual own descriptor
before every push. Each row and each function rest array is fresh. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCallbackLog
open Objects
open Strings.CallbackLog (bindThis rest push Pushed)
open Values (Text)
open StringScripts (World)

def global : ObjectId := 23
def log : ObjectId := 24
def function : ObjectId := 25

def count (h : World) := h.extra.count "row"

def tick (h : World) : World := {h with extra.ticks := "row" :: h.extra.ticks}

def record (strict : Bool) (h : World) (vs : List Objects.Value) : Option World := do
  let args ← rest vs
  let (_,t) := h.allocate args
  let row ← rest (bindThis strict global :: vs)
  let (index,u) := t.allocate row
  let o ← u.node log
  let stored ← push o (count h) (.object index)
  return tick (u.setNode log stored)

def Recorded (strict : Bool) (h : World) (vs : List Objects.Value) (result : World) :=
  Spread.Expands Strings.CallbackLog.iterator vs ⟨.exhausted,[],vs⟩ ∧
  count result = count h + 1 ∧
  ∃ args row before after,
    rest vs = some args ∧ rest (bindThis strict global :: vs) = some row ∧
    let t := (h.allocate args).2
    let item := t.allocate row
    h.node h.nodes.length = none ∧ t.node h.nodes.length = some args ∧
    t.node item.1 = none ∧ item.2.node item.1 = some row ∧
    item.2.node log = some before ∧ Pushed before (count h) (.object item.1) after ∧
    result = tick (item.2.setNode log after)

theorem recorded (ok : record strict h vs = some result) : Recorded strict h vs result := by
  obtain ⟨args,made,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨row,built,rest⟩ := Assign.bind_some_iff.mp more
  obtain ⟨o,node,tail⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨stored,push,done⟩ := Assign.bind_some_iff.mp tail
  cases done
  let t := (h.allocate args).2
  exact ⟨Strings.CallbackLog.expanded _,rfl,args,row,o,stored,made,built,
    h.allocate_fresh args,h.node_allocate args,t.allocate_fresh row,t.node_allocate row,
    node,Strings.CallbackLog.pushed push,rfl⟩

def callback (strict : Bool) (replacement : Text) : StringCallback.Callback :=
  fun h args => do return (.normal (.primitive (.text replacement)),← record strict h args)

def library (strict : Bool) (replacement : Text) :=
  StringCallback.ops function (callback strict replacement)

def job (s q : Text) : Strings.Functional.Job := ⟨.object function,s,q⟩

theorem entry (small : Strings.allowed replacement = true)
    (applied : Strings.Functional.Applied (library strict replacement).strings
      (job s q) h i (.normal text,t)) :
    text = replacement ∧ Recorded strict h ((job s q).args i) t := by
  obtain ⟨v,u,called,converted⟩ := Strings.Functional.normal applied
  change (library strict replacement).strings.conversion.call h (.object function)
    .undef ((job s q).args i) = _ at called
  rw [library,StringCallback.invoke] at called
  obtain ⟨after,logged,done⟩ := Assign.bind_some_iff.mp called
  cases done
  have eq := (Strings.MatchCreation.primitive small (library strict replacement).strings u).symm.trans
    (Strings.coerce_iff.mpr converted)
  cases eq
  exact ⟨rfl,recorded logged⟩

inductive RecordedAll (strict : Bool) (s q : Text) : World → List Nat → World → Prop where
  | empty : RecordedAll strict s q h [] h
  | next : Recorded strict h ((job s q).args i) t →
      RecordedAll strict s q t is u → RecordedAll strict s q h (i :: is) u

theorem entries (small : Strings.allowed replacement = true)
    (past : Strings.Functional.Prior (library strict replacement).strings
      (job s q) h is u) : RecordedAll strict s q h is u := by
  induction past with
  | nil => exact .empty
  | step applied _ ih => exact .next (entry small applied).2 ih

theorem RecordedAll.size (logged : RecordedAll strict s q h is u) :
    count u = count h + is.length := by
  induction logged with
  | empty => rfl
  | next step _ ih =>
    rw [ih,step.2.1,List.length_cons,Nat.add_right_comm,Nat.add_assoc]

end JsProof.Test262.StringCallbackLog

import Test262RegExpIndexCounterRealm

/-! No global or sticky flag. Even here, read lastIndex and perform
its entire numeric conversion before choosing zero as the start.
The conversion heap, including captured updates, feeds materialization. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpIndexCounter
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpCursor (Context Method)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpClosures (write localVar)
open RegExpReplaceCounter (num)
open RegExpMatchReject (put written)
open RegExpCore (AnswerId Materialized)
open Strings.Composition (text)

structure Instruction where
  fields : List Field
  subject : Text
  deriving Lean.ToExpr

def indexRead (x : Context) (a : Index) : Lookup := ⟨x.id,lastKey,.object a.receiver⟩

def Converted (x : Context) (a : Index) (name : String) (s : Text) (h : World)
    (out : Outcome State AnswerId) :=
  ∃ n u r, Strings.Coerced (ops a name).strings h (.object a.receiver) .number
    (ops a name).strings.codec.asNumber (.normal n,u) ∧ x.code.start n = 0 ∧
    x.code.Selected s n r ∧
    Materialized (ops a name).arrayPrototype s x.code.captures u r out

theorem converted {x : Context} (off : x.code.stateful = false)
    (read : (indexRead x a).Read h) (ok : Text.Representable s)
    (ran : RegExpCore.exec (ops a name) x.slots h (.object x.id) (text s) =
      some (.normal v,t)) : Converted x a name s h (.normal v,t) := by
  cases (RegExpCore.exec_iff x.branded).mp ran with
  | normal cast executed =>
    have eq := (Strings.Composition.as_text ok (ops a name).strings h).symm.trans
      (Strings.coerce_iff.mpr cast)
    cases Option.some.inj eq
    obtain ⟨_,got⟩ := executed
    cases got with
    | normal seen tail =>
      have same := (get_iff.mp read).symm.trans (get_iff.mp seen)
      cases Option.some.inj same
      cases tail with
      | normal numeric out =>
        rename_i n u
        obtain ⟨r,chosen,done⟩ := out
        have hit := RegExpCore.disabled (ops := ops a name) (i := x.id) (r := r)
          (s := s) (h := u) (out := (.normal v,t)) off n
        exact ⟨n,u,r,numeric,hit.1,chosen,hit.2.mp done⟩

def step (x : Context) (name : String) (i : Instruction) (h : World) : Option World := do
  let a ← build i.fields (empty h)
  let u ← place a x
  if !x.code.stateful && Strings.allowed i.subject && (Method.exec.lookup x.id).check u &&
      (indexRead x a).check u then
    let (.normal _,t) ← RegExpCore.exec (ops a name) x.slots u (.object x.id)
      (text i.subject) | none
    return t
  else none

def Stepped (x : Context) (name : String) (i : Instruction) (h t : World) :=
  ∃ a u v, Builds i.fields (empty h) a ∧
    Objects.Set StringScripts.getter a.heap x.id lastKey (.object a.receiver)
      (.object x.id) 3 (.normal true,u) ∧ x.code.stateful = false ∧
    (Method.exec.lookup x.id).Read u ∧ (indexRead x a).Read u ∧
    RegExpCore.exec (ops a name) x.slots u (.object x.id) (text i.subject) =
      some (.normal v,t) ∧ Converted x a name i.subject u (.normal v,t)

theorem stepped (ok : step x name i h = some t) : Stepped x name i h t := by
  unfold step at ok
  obtain ⟨a,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,assigned,tail⟩ := Assign.bind_some_iff.mp rest
  split at tail
  next yes =>
    obtain ⟨prev,idx⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨prev,m⟩ := Bool.and_eq_true_iff.mp prev
    obtain ⟨off,allowed⟩ := Bool.and_eq_true_iff.mp prev
    have c : x.code.stateful = false := by
      cases flag : x.code.stateful with
      | false => rfl
      | true => rw [flag] at off; cases off
    have read := Lookup.read idx
    obtain ⟨_,ran,finish⟩ := Assign.bind_some_iff.mp tail
    split at finish
    next =>
      cases finish
      exact ⟨a,u,_,builds made,placed assigned,c,Lookup.read m,read,ran,
        converted c read (Strings.allowed_iff.mp allowed) ran⟩
    next => cases finish
  next => cases tail

end JsProof.Test262.RegExpIndexCounter

import Test262RegExpResult
import Test262RegExpAttributes

/-! Repeated dynamic exec using either a call counter or a previously
allocated result. A selected branch allocates a new ordinary result.
A captured branch can first write a coercion object to lastIndex.
Both paths commit their effects before match-string conversion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSeries
open Objects
open Values (Datum)
open StringScripts (World getter)
open RegExpClosures (increment incremented localVar write read_back Reply)
open RegExpMatchReject (put written)

abbrev Fields := List (Key × Datum)
abbrev Branches := List (Nat × Fields)

def data (fields : Fields) : RegExpMatch.Fields :=
  fields.map fun p => (p.1,.datum p.2)

def choose (value : Datum) : Branches → Option Fields
  | [] => none
  | (n,fields) :: rest =>
    if Harness.strict value (.number (.ofNat n)) then some fields else choose value rest

inductive Chosen (value : Datum) : Branches → Option Fields → Prop where
  | absent : Chosen value [] none
  | hit : Harness.strict value (.number (.ofNat n)) = true →
      Chosen value ((n,fields) :: rest) (some fields)
  | miss : Harness.strict value (.number (.ofNat n)) = false → Chosen value rest result →
      Chosen value ((n,fields) :: rest) result

theorem chosen (value : Datum) (cases : Branches) : Chosen value cases (choose value cases) := by
  induction cases with
  | nil => exact .absent
  | cons p rest ih =>
    obtain ⟨n,fields⟩ := p
    rw [choose]
    split
    next yes => exact .hit yes
    next no => exact .miss (Bool.eq_false_iff.mpr no) ih

def answer : Option Fields → World → Option Reply
  | none,h => some (.normal (.primitive .null),h)
  | some fields,h => do
    let (i,t) ← RegExpMatch.fields h (data fields)
    return (.normal (.object i),t)

inductive Answered (h : World) : Option Fields → Reply → Prop where
  | absent : Answered h none (.normal (.primitive .null),h)
  | fresh : RegExpMatch.fields h (data fields) = some (i,t) → h.node i = none →
      Answered h (some fields) (.normal (.object i),t)

theorem answered (ok : answer fields h = some out) : Answered h fields out := by
  cases fields with
  | none => cases ok;exact .absent
  | some fields =>
    rw [answer] at ok
    obtain ⟨⟨i,t⟩,made,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    obtain ⟨_,_,_,_,fresh,_⟩ := RegExpMatch.object_created made
    exact .fresh made fresh

def counted (name : String) (cases : Branches) (h : World) : Option Reply := do
  let t ← increment h name
  let .primitive d ← localVar t name | none
  answer (choose d cases) t

def Counted (name : String) (cases : Branches) (h : World) (out : Reply) :=
  ∃ n t pick, n < ArraySearch.limit ∧
    localVar h name = some (.primitive (.number (.ofNat n))) ∧
    increment h name = some t ∧ t.nodes = h.nodes ∧
    localVar t name = some (.primitive (.number (.ofNat (n+1)))) ∧
    Chosen (.number (.ofNat (n+1))) cases pick ∧ Answered t pick out

theorem branched (ok : counted name cases h = some out) : Counted name cases h out := by
  obtain ⟨t,add,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨n,bound,old,new,nodes⟩ := incremented add
  rw [new] at rest
  exact ⟨n,t,_,bound,old,add,nodes,new,chosen ..,answered rest⟩

def update (rx : ObjectId) (h : World) : Option ObjectId → Option World
  | none => some h
  | some index => put h rx RegExpExec.lastKey (.object index)

def Updated (rx : ObjectId) (h : World) (pre : Option ObjectId) (t : World) :=
  match pre with
  | none => h = t
  | some index => Objects.Set getter h rx RegExpExec.lastKey (.object index)
      (.object rx) 3 (.normal true,t)

theorem updated (ok : update rx h pre = some t) : Updated rx h pre t := by
  cases pre with
  | none => exact Option.some.inj ok
  | some => exact written ok

def flag (b : Bool) := Objects.Value.primitive (.flag b)

def once (rx : ObjectId) (name : String) (i : ObjectId) (pre : Option ObjectId)
    (h : World) : Option Reply :=
  match localVar h name with
  | some (.primitive (.flag true)) => some (.normal (.primitive .null),h)
  | some (.primitive (.flag false)) => do
    let t ← update rx h pre
    return (.normal (.object i),write t name (flag true))
  | _ => none

inductive Replied (rx : ObjectId) (name : String) (i : ObjectId) (pre : Option ObjectId)
    (h : World) : Reply → Prop where
  | finished : localVar h name = some (flag true) →
      Replied rx name i pre h (.normal (.primitive .null),h)
  | first : localVar h name = some (flag false) → Updated rx h pre t →
      localVar (write t name (flag true)) name = some (flag true) →
      Replied rx name i pre h (.normal (.object i),write t name (flag true))

theorem replied (ok : once rx name i pre h = some out) : Replied rx name i pre h out := by
  unfold once at ok
  split at ok
  next yes => cases ok;exact .finished yes
  next no =>
    obtain ⟨t,update,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .first no (updated update) (read_back ..)
  next => cases ok

end JsProof.Test262.RegExpSeries

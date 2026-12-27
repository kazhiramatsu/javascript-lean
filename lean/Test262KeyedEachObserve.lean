import Test262KeyedEachInvoke

/-!
Observer labels are inert strings. Each indexed read first resolves its
buffer. A second Get on a recorded object is performed only for explicit
property syntax. Returned objects retain identity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open KeyedTable (Brand Binding Leaf)
open Keyed (Entry)

def field (h : World) (v : V) : Option String → Option V
  | none => some v
  | some x => do
    let .object i := v | none
    ObjectBox.read h i (key x)

def Field (h : World) (v w : V) : Option String → Prop
  | none => v = w
  | some x => ∃ i, v = .object i ∧ ClassBoxed.Data h i (key x) w

def get (s : State) (x : String) (k : Key) : Option V := do
  let i ← KeyedTable.bound s.store x
  ObjectBox.read s.heap i k

def ReadData (s : State) (x : String) (k : Key) (v : V) :=
  ∃ i, s.get x = some (.object i) ∧ ClassBoxed.Data s.heap i k v

def actual (s : State) : Actual → Option V
  | .counter x => do return .primitive (.number (.ofNat (← s.count x)))
  | .length x => get s x Assign.lengthKey
  | .property x prop => get s x (key prop)
  | .indexed x i k => do field s.heap (← get s x (Assign.indexKey i)) k

def Seen (s : State) (v : V) : Actual → Prop
  | .counter x => ∃ n, s.count x = some n ∧ v = .primitive (.number (.ofNat n))
  | .length x => ReadData s x Assign.lengthKey v
  | .property x prop => ReadData s x (key prop) v
  | .indexed x i k => ∃ w, ReadData s x (Assign.indexKey i) w ∧ Field s.heap w v k

def expectedOuter (s : State) : Expected → Option (V × State)
  | .leaf x => do
    let (v,t) ← KeyedTable.value s.store x
    return (v,s.update t)
  | .outer x => do return (← s.get x,s)
  | .scriptThis => some (.object global,s)

def observe (s : State) (a : Actual) (e : Expected) : Option State := do
  let v ← actual s a
  let (w,t) ← expectedOuter s e
  guard (decide (v = w))
  return t

def Observed (s : State) (a : Actual) (e : Expected) (t : State) :=
  ∃ v, Seen s v a ∧ expectedOuter s e = some (v,t)

def check (r : History) : Check → Option State
  | .normal | .undef => if r.error.isNone then some r.state else none
  | .result b => if r.error.isNone then r.state.assign b "result" .undef else none
  | .raises err => if r.error = some err then some r.state else none

def Checked (r : History) (s : State) : Check → Prop
  | .normal | .undef => r.error = none ∧ r.state = s
  | .result b => r.error = none ∧ r.state.assign b "result" .undef = some s
  | .raises err => r.error = some err ∧ r.state = s

variable {s t : State} {h : World} {v w : V} {k : Option String} {key : Key}
  {x : String} {a : Actual} {e : Expected} {r : History} {ch : Check}

theorem field_iff : field h v k = some w ↔ Field h v w k := by
  cases k with
  | none => exact (Option.some.injEq _ _).to_iff
  | some _ =>
    constructor
    · intro ok
      cases v with
      | object i => exact ⟨i,rfl,ClassBoxed.data_iff.mp ok⟩
      | _ => cases ok
    · rintro ⟨_,rfl,ok⟩;exact ok.1

theorem get_iff : get s x key = some v ↔ ReadData s x key v := by
  constructor
  · intro ok
    obtain ⟨_,bound,seen⟩ := unpack ok
    exact ⟨_,KeyedTable.bound_iff.mp bound,ClassBoxed.data_iff.mp seen⟩
  · rintro ⟨_,bound,seen⟩;exact repack (KeyedTable.bound_iff.mpr bound) seen.1

theorem actual_iff : actual s a = some v ↔ Seen s v a := by
  cases a with
  | length _ | property _ _ => exact get_iff
  | counter _ =>
    constructor
    · intro ok;obtain ⟨_,found,done⟩ := unpack ok;cases done;exact ⟨_,found,rfl⟩
    · rintro ⟨_,found,rfl⟩;exact repack found rfl
  | indexed _ _ _ =>
    constructor
    · intro ok;obtain ⟨_,found,prop⟩ := unpack ok;exact ⟨_,get_iff.mp found,field_iff.mp prop⟩
    · rintro ⟨_,found,prop⟩;exact repack (get_iff.mpr found) (field_iff.mpr prop)

theorem observe_iff : observe s a e = some t ↔ Observed s a e t := by
  constructor
  · intro ok
    obtain ⟨_,seen,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,other,ok⟩ := unpack ok
    obtain ⟨_,same,done⟩ := unpack ok
    cases of_decide_eq_true (guarded same)
    cases done
    exact ⟨_,actual_iff.mp seen,other⟩
  · rintro ⟨_,seen,other⟩
    exact repack (actual_iff.mpr seen) (repack other (repack (x := ()) (by rw [decide_eq_true rfl];rfl) rfl))

theorem check_iff : check r ch = some s ↔ Checked r s ch := by
  cases ch with
  | raises err =>
    rw [check,Checked]
    split
    next hit => exact ⟨fun ok => ⟨hit,Option.some.inj ok⟩,fun ok => congrArg some ok.2⟩
    next miss =>
      constructor
      · intro ok;cases ok
      · intro ok;exact False.elim (miss ok.1)
  | result b =>
    rw [check,Checked]
    cases r.error with
    | none => exact ⟨fun ok => ⟨rfl,ok⟩,fun ok => ok.2⟩
    | some e => constructor <;> first | rintro ⟨eq,_⟩;cases eq | intro ok;cases ok
  | _ =>
    rw [check,Checked]
    cases r.error with
    | none => exact ⟨fun ok => ⟨rfl,Option.some.inj ok⟩,fun ok => congrArg some ok.2⟩
    | some e => constructor <;> first | rintro ⟨eq,_⟩;cases eq | intro ok;cases ok
end JsProof.Test262.KeyedEach

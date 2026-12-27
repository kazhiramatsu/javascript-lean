import Test262KeyedEachEffects

/-!
Each callback has its own local frame. A return stops this invocation
only and discards its return value. A throw instead ends the traversal.
A failed comparison yields no witness and cannot masquerade as a
callback throw caught by an enclosing assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open KeyedTable (Brand Binding Leaf)
open Keyed (Entry)

inductive Flow where
  | proceed (f : Frame)
  | stop (reason : Option Fault)

def inner (s : State) (f : Frame) : Inner → Option (Flow × State)
  | .record mode => do return (.proceed f,← append s f mode)
  | .localShift => do
    let (v,t) ← editArray s "expects" .shift []
    return (.proceed {f with localValue := some v},t)
  | .compare same ref exp => do
    let (v,t) ← expected s f exp
    guard (decide (decide (f.ref ref = v) = same))
    return (.proceed f,t)
  | .update test cmp edits => do return (.proceed f,← branch s f test cmp edits)
  | .increment x => do return (.proceed f,← s.increment x)
  | .raises err => some (.stop (some err),s)
  | .returnTrue => some (.stop none,s)

def InnerStep (s : State) (f : Frame) (out : Flow) (t : State) : Inner → Prop
  | .record mode => Appended s f mode t ∧ out = .proceed f
  | .localShift => ∃ v, EditedArray s "expects" .shift [] v t ∧
      out = .proceed {f with localValue := some v}
  | .compare same ref exp => ∃ v, ExpectedValue s f v t exp ∧ decide (f.ref ref = v) = same ∧
      out = .proceed f
  | .update test cmp edits => Branch s f test cmp edits t ∧ out = .proceed f
  | .increment x => s.increment x = some t ∧ out = .proceed f
  | .raises err => t = s ∧ out = .stop (some err)
  | .returnTrue => t = s ∧ out = .stop none

def body (s : State) (f : Frame) : List Inner → Option (Option Fault × State)
  | [] => some (none,s)
  | op::more => do
    let (out,t) ← inner s f op
    match out with
    | .stop err => return (err,t)
    | .proceed g => body t g more

inductive Body : State → Frame → List Inner → Option Fault → State → Prop
  | nil : Body s f [] none s
  | next : InnerStep s f (.proceed g) t op → Body t g more err z → Body s f (op::more) err z
  | stop : InnerStep s f (.stop err) t op → Body s f (op::more) err t

def action (site : Site) : Keyed.Callback State Fault := fun s e => do
  let (f,t) ← enter site s e
  body t f site.fn.body

def Called (site : Site) (s : State) (e : Entry) (err : Option Fault) (z : State) :=
  ∃ f t, Entered site s e f t ∧ Body t f site.fn.body err z

variable {s t z : State} {f : Frame} {out : Flow} {op : Inner}
  {xs : List Inner} {err : Option Fault} {site : Site} {e : Entry}

theorem inner_iff : inner s f op = some (out,t) ↔ InnerStep s f out t op := by
  cases op with
  | record mode =>
    constructor
    · intro ok
      obtain ⟨_,added,done⟩ := unpack ok
      cases done;exact ⟨append_iff.mp added,rfl⟩
    · rintro ⟨added,rfl⟩; exact repack (append_iff.mpr added) rfl
  | localShift =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,shifted,done⟩ := unpack ok
      cases done;exact ⟨_,editArray_iff.mp shifted,rfl⟩
    · rintro ⟨_,shifted,rfl⟩;exact repack (editArray_iff.mpr shifted) rfl
  | compare same ref exp =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,seen,ok⟩ := unpack ok
      obtain ⟨_,eq,done⟩ := unpack ok
      cases done
      exact ⟨_,expected_iff.mp seen,of_decide_eq_true (guarded eq),rfl⟩
    · rintro ⟨_,seen,eq,rfl⟩
      exact repack (expected_iff.mpr seen) (repack (x := ()) (by rw [decide_eq_true eq];rfl) rfl)
  | update test cmp edit =>
    constructor
    · intro ok
      obtain ⟨_,ran,done⟩ := unpack ok
      cases done;exact ⟨branch_iff.mp ran,rfl⟩
    · rintro ⟨ran,rfl⟩;exact repack (branch_iff.mpr ran) rfl
  | increment x =>
    constructor
    · intro ok
      obtain ⟨_,ran,done⟩ := unpack ok
      cases done;exact ⟨ran,rfl⟩
    · rintro ⟨ran,rfl⟩;exact repack ran rfl
  | _ =>
    constructor
    · intro ok;cases ok;exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩;rfl

theorem body_iff : body s f xs = some (err,t) ↔ Body s f xs err t := by
  constructor
  · intro ok
    induction xs generalizing s f with
    | nil => cases ok; exact .nil
    | cons _ _ ih =>
      obtain ⟨⟨flow,_⟩,first,more⟩ := unpack ok
      cases flow with
      | stop _ => cases more;exact .stop (inner_iff.mp first)
      | proceed _ => exact .next (inner_iff.mp first) (ih more)
  · intro ok
    induction ok with
    | nil => rfl
    | next first _ more => exact repack (inner_iff.mpr first) more
    | stop first => exact repack (inner_iff.mpr first) rfl

theorem action_iff : action site s e = some (err,z) ↔ Called site s e err z := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,bound,ran⟩ := unpack ok
    exact ⟨_,_,enter_iff.mp bound,body_iff.mp ran⟩
  · rintro ⟨_,_,bound,ran⟩
    exact repack (enter_iff.mpr bound) (body_iff.mpr ran)
end JsProof.Test262.KeyedEach

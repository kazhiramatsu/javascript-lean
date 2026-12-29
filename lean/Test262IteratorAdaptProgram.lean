import Test262IteratorAdaptInputs

/-! Test the return identity and both sides of the protocol boundary.
Invalid primitive inputs and invalid @@iterator properties are
separate expression forms, evaluated before From.run. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorAdapt
open Objects
open GeneratorMeta (V guarded)
open IteratorInputs (Atom State demand)
open IteratorFrom (initial)
open IteratorTrace (Memory root)
open IteratorStream (iteratorKey)

structure Bad where
  field : Bool
  value : Atom
  deriving Repr, Lean.ToExpr

def argument (s : State) (q : Bad) : Option (V × State) := do
  let (.normal v,t) ← demand s q.value | none
  if q.field then
    let (i,h) := t.heap.allocate {prototype := some root,properties := [(iteratorKey,.fresh v)]}
    return (.object i,{t with heap := h})
  return (v,t)

def rejectAll (s : State) : List Bad → Option State
  | [] => some s
  | q :: rest => do
    let (v,t) ← argument s q
    let (.typeError,h) ← convert (IteratorFrom.hooks {}) t.heap v | none
    rejectAll {t with heap := h} rest

inductive Rejected : State → List Bad → State → Prop where
  | nil : Rejected s [] s
  | cons : argument s q = some (v,t) → Converted (IteratorFrom.hooks {}) t.heap v (.typeError,h) →
      Rejected {t with heap := h} qs out → Rejected s (q :: qs) out

theorem rejected {s qs out} (ok : rejectAll s qs = some out) : Rejected s qs out := by
  induction qs generalizing s with
  | nil => cases ok; exact .nil
  | cons q qs ih =>
    obtain ⟨⟨v,t⟩,value,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨tag,h⟩,called,more⟩ := Assign.bind_some_iff.mp rest
    cases tag with
    | typeError => exact .cons value (converted called) (ih more)
    | _ => cases more

def same (s : Source) : Option Memory := do
  let (.normal w,h) ← adapt s | none
  guard (decide (s.receiver = w.id))
  return h

def Same (s : Source) (t : Memory) :=
  ∃ w, Converted (IteratorFrom.hooks s.env) s.heap (.object s.receiver) (.normal w,t) ∧
    s.receiver = w.id

theorem same_ok {s t} (ok : same s = some t) : Same s t := by
  obtain ⟨⟨status,z⟩,call,rest⟩ := Assign.bind_some_iff.mp ok
  cases status with
  | normal w =>
    obtain ⟨_,guardedId,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact ⟨w,converted call,of_decide_eq_true (guarded guardedId)⟩
  | _ => cases rest

structure Contrast where
  test : Test
  before : Bool
  different : Bool
  after : Bool
  deriving Repr, Lean.ToExpr

def observe (s : Source) (q : Contrast) : Option Memory := do
  guard (decide (inspect s.heap s.receiver q.test = some q.before))
  let (.normal w,t) ← adapt s | none
  guard (decide (decide (s.receiver ≠ w.id) = q.different))
  guard (decide (inspect t w.id q.test = some q.after))
  return t

def Observed (s : Source) (q : Contrast) (t : Memory) :=
  Inspected s.heap s.receiver q.before q.test ∧
    ∃ w, Converted (IteratorFrom.hooks s.env) s.heap (.object s.receiver) (.normal w,t) ∧
      decide (s.receiver ≠ w.id) = q.different ∧ Inspected t w.id q.after q.test

theorem observed {s q t} (ok : observe s q = some t) : Observed s q t := by
  obtain ⟨_,pre,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨status,z⟩,call,rest⟩ := Assign.bind_some_iff.mp rest
  cases status with
  | normal w =>
    obtain ⟨_,id,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,post,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact ⟨inspected (of_decide_eq_true (guarded pre)),w,converted call,
      of_decide_eq_true (guarded id),inspected (of_decide_eq_true (guarded post))⟩
  | _ => cases rest

def both (spec : ClassSpec) (xs : List Nat) : Option Memory := do
  let s ← source spec
  let t ← same s
  let a ← arraySource t xs
  same a

inductive Program where
  | invalid (qs : List Bad)
  | identity (spec : ClassSpec) (items : List Nat)
  | wrapper (spec : ClassSpec) (q : Contrast)
  deriving Repr, Lean.ToExpr

def start : State := ⟨initial,none,[]⟩

def check : Program → Bool
  | .invalid qs => (rejectAll start qs).isSome
  | .identity spec xs => (both spec xs).isSome
  | .wrapper spec q => ((source spec).bind (fun s => observe s q)).isSome

def Verified : Program → Prop
  | .invalid qs => ∃ t, Rejected start qs t
  | .identity spec xs => ∃ s t a u, source spec = some s ∧ Same s t ∧
      arraySource t xs = some a ∧ Same a u
  | .wrapper spec q => ∃ s t, source spec = some s ∧ Observed s q t

theorem verified {p} (ok : check p = true) : Verified p := by
  cases p with
  | invalid qs =>
    cases done : rejectAll start qs with
    | none => rw [check,done] at ok; cases ok
    | some t => exact ⟨t,rejected done⟩
  | identity spec xs =>
    cases done : both spec xs with
    | none => rw [check,done] at ok; cases ok
    | some u =>
      obtain ⟨s,made,rest⟩ := Assign.bind_some_iff.mp done
      obtain ⟨t,first,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨a,array,last⟩ := Assign.bind_some_iff.mp rest
      exact ⟨s,t,a,u,made,same_ok first,array,same_ok last⟩
  | wrapper spec q =>
    cases made : source spec with
    | none => rw [check,made] at ok; cases ok
    | some s =>
      cases done : observe s q with
      | none => rw [check,made,Option.bind_some,done] at ok; cases ok
      | some t => exact ⟨s,t,made,observed done⟩

end JsProof.Test262.IteratorAdapt

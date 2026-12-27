import ObjectDescriptor
import ObjectRules

/-! ToPropertyDescriptor (ECMA-262, 2025 §6.2.6). The descriptor object
and its prototype chain are ordinary objects. Every lookup uses the heap
left by the previous getter. A missing property contributes no field.
An existing getterless accessor contributes the value undefined. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Properties

inductive Field where
  | enumerable | configurable | value | writable | getter | setter
  deriving Repr, DecidableEq, Lean.ToExpr

def order : List Field :=
  [.enumerable, .configurable, .value, .writable, .getter, .setter]

def Field.spelling : Field → String
  | .enumerable => "enumerable"
  | .configurable => "configurable"
  | .value => "value"
  | .writable => "writable"
  | .getter => "get"
  | .setter => "set"

-- All six attribute names are ASCII, with one code unit per byte.
def Field.key (f : Field) : Key := .string ((bytes f.spelling).map Char.toNat)

def truthy : Value → Bool
  | .primitive p => p.truth
  | .object _ | .symbol _ => true

def functionId (callable : ObjectId → Bool) : Value → Option (Option ObjectId)
  | .primitive .undef => some none
  | .object i => if callable i then some (some i) else none
  | _ => none

-- None signals the TypeError from a non-callable accessor.
def Field.fill (callable : ObjectId → Bool) (d : Fields) (v : Value) : Field → Option Fields
  | .enumerable => some { d with enumerable := some (truthy v) }
  | .configurable => some { d with configurable := some (truthy v) }
  | .value => some { d with value := some v }
  | .writable => some { d with writable := some (truthy v) }
  | .getter => do
    let f ← functionId callable v
    return { d with getter := some f }
  | .setter => do
    let f ← functionId callable v
    return { d with setter := some f }

structure Hooks (S : Type) where
  call : Calls S
  callable : Heap S → ObjectId → Bool

variable {S : Type}

def consume (hooks : Hooks S) (d : Fields) (f : Field) :
    Outcome S Value → Outcome S Fields
  | (.typeError,h) => (.typeError,h)
  | (.throwValue x,h) => (.throwValue x,h)
  | (.normal v,h) =>
    match f.fill (hooks.callable h) d v with
    | some next => (.normal next,h)
    | none => (.typeError,h)

-- HasProperty and the lookup part of Get coincide here. No code can
-- run between the two ordinary lookups. A getter runs with the original
-- descriptor object as its receiver even when found in a prototype.
def fetch (hooks : Hooks S) (source fuel : Nat) (h : Heap S) (d : Fields) (f : Field) :
    Option (Outcome S Fields) :=
  match search h source f.key fuel with
  | none => none
  | some none => some (.normal d,h)
  | some (some hit) =>
    some (consume hooks d f (readDescriptor hooks.call h (.object source) (some hit.descriptor)))

inductive Fetch (hooks : Hooks S) (source fuel : Nat) (h : Heap S) (d : Fields)
    (f : Field) : Outcome S Fields → Prop where
  | skip (absent : Search h source f.key fuel none) : Fetch hooks source fuel h d f (.normal d,h)
  | read (present : Search h source f.key fuel (some hit))
      (step : Read hooks.call h (.object source) (some hit.descriptor) result) :
      Fetch hooks source fuel h d f (consume hooks d f result)

def finish (d : Fields) (h : Heap S) : Outcome S Fields :=
  if d.valid then (.normal d,h) else (.typeError,h)

def convert (hooks : Hooks S) (source fuel : Nat) (h : Heap S) (d : Fields) :
    List Field → Option (Outcome S Fields)
  | [] => some (finish d h)
  | f :: fs =>
    match fetch hooks source fuel h d f with
    | none => none
    | some (.normal next,t) => convert hooks source fuel t next fs
    | some (.typeError,t) => some (.typeError,t)
    | some (.throwValue x,t) => some (.throwValue x,t)

inductive Converts (hooks : Hooks S) (source fuel : Nat) :
    Heap S → Fields → List Field → Outcome S Fields → Prop where
  | done : Converts hooks source fuel h d [] (finish d h)
  | next : Fetch hooks source fuel h d f (.normal next,t) →
      Converts hooks source fuel t next fs out → Converts hooks source fuel h d (f :: fs) out
  | invalid : Fetch hooks source fuel h d f (.typeError,t) →
      Converts hooks source fuel h d (f :: fs) (.typeError,t)
  | abrupt : Fetch hooks source fuel h d f (.throwValue x,t) →
      Converts hooks source fuel h d (f :: fs) (.throwValue x,t)

def toDescriptor (hooks : Hooks S) (h : Heap S) (fuel : Nat) :
    Value → Option (Outcome S Fields)
  | .object i => convert hooks i fuel h {} order
  | _ => some (.typeError,h)

variable {hooks : Hooks S} {source fuel : Nat} {h t : Heap S} {d next : Fields}
  {f : Field} {fs : List Field} {out : Outcome S Fields}

theorem Fetch.run (step : Fetch hooks source fuel h d f out) :
    fetch hooks source fuel h d f = some out := by
  cases step with
  | skip missing => rw [fetch,missing.run]
  | read found access =>
    rw [fetch,found.run]
    rw [← read_iff.mp access]

theorem fetch_iff : fetch hooks source fuel h d f = some out ↔ Fetch hooks source fuel h d f out := by
  refine ⟨?_,Fetch.run⟩
  unfold fetch
  cases s : search h source f.key fuel with
  | none => intro e; cases e
  | some found =>
    cases found with
    | none => intro e; cases e; exact .skip (search_iff.mpr s)
    | some hit =>
      intro e
      cases e
      exact .read (search_iff.mpr s) (read_iff.mpr rfl)

theorem Converts.run (steps : Converts hooks source fuel h d fs out) :
    convert hooks source fuel h d fs = some out := by
  induction steps with
  | done => rfl
  | next fetchStep _ ih => rw [convert,fetchStep.run]; exact ih
  | invalid fetchStep | abrupt fetchStep => rw [convert,fetchStep.run]

theorem convert_iff :
    convert hooks source fuel h d fs = some out ↔ Converts hooks source fuel h d fs out := by
  refine ⟨?_,Converts.run⟩
  induction fs generalizing h d with
  | nil => intro e; cases e; exact .done
  | cons f fs ih =>
    rw [convert]
    cases r : fetch hooks source fuel h d f with
    | none => intro e; cases e
    | some result =>
      obtain ⟨c,t⟩ := result
      cases c with
      | normal next => intro e; exact .next (fetch_iff.mp r) (ih e)
      | typeError => intro e; cases e; exact .invalid (fetch_iff.mp r)
      | throwValue x => intro e; cases e; exact .abrupt (fetch_iff.mp r)

theorem Fetch.mono {n} (a : Fetch hooks source fuel h d f out) (enough : fuel ≤ n) :
    Fetch hooks source n h d f out := by
  cases a with
  | skip miss => exact .skip (miss.mono enough)
  | read found access => exact .read (found.mono enough) access

theorem Converts.mono {n} (a : Converts hooks source fuel h d fs out) (enough : fuel ≤ n) :
    Converts hooks source n h d fs out := by
  induction a with
  | done => exact .done
  | next one _ ih => exact .next (one.mono enough) ih
  | invalid one => exact .invalid (one.mono enough)
  | abrupt one => exact .abrupt (one.mono enough)

theorem Converts.deterministic {n other} (a : Converts hooks source fuel h d fs out)
    (b : Converts hooks source n h d fs other) : out = other :=
  Option.some.inj (((a.mono (Nat.le_max_left fuel n)).run).symm.trans
    (b.mono (Nat.le_max_right fuel n)).run)

theorem Converts.valid (a : Converts hooks source fuel h d fs out) :
    out.1 = .normal next → next.valid = true := by
  induction a with
  | @done h d =>
    unfold finish
    cases v : d.valid
    · intro e; cases e
    · intro e; cases e; exact v
  | next _ _ ih => exact ih
  | invalid _ | abrupt _ => intro e; cases e

theorem toDescriptor_valid {v : Value}
    (ok : toDescriptor hooks h fuel v = some (.normal next,t)) : next.valid = true := by
  cases v with
  | object i => exact (convert_iff.mp ok).valid rfl
  | _ => cases ok

end JsProof.Objects.Properties

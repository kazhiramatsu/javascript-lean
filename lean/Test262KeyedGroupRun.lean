import Test262KeyedGroupObserve

/-!
Exact normal and abrupt completion checks, then source assertions.
Failure to model an operation never stands for an expected throw.
The budget is a search bound only. The theorem uses finite derivations
and does not depend on the chosen bound.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedGroup
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Groups (Mode)
open ObjectBox (World)
open Keyed.Groups (Request Group Rows Origin End)


def finish (m : Mode) (h : Memory) (gs : Rows) :
    Option Expected → Objects.Completion Unit → Option (Option Output)
  | none,.normal () => do return some (← materialize m h gs)
  | some .typeError,.typeError => some none
  | some .testError,.throwValue (.object i) => do
    guard (decide (h.extra.error = some i))
    return none
  | _,_ => none

inductive Completed (m : Mode) (h : Memory) (gs : Rows) :
    Option Expected → Objects.Completion Unit → Option Output → Prop
  | normal : Produced m h gs o → Completed m h gs none (.normal ()) (some o)
  | typeError : Completed m h gs (some .typeError) .typeError none
  | testError : h.extra.error = some i →
      Completed m h gs (some .testError) (.throwValue (.object i)) none

def limit : Source → Nat
  | .array xs => 12 + 3 * xs.length
  | .string s => 12 + 3 * min s.length 64
  | _ => 12

def drive (x : Exercise) : Option (Finished x) := do
  let (req,h) ← setup x
  Keyed.Groups.run req (methods x) (limit x.source) h (Keyed.Groups.start x.mode)

def Derived (x : Exercise) (out : Finished x) :=
  ∃ req h, setup x = some (req,h) ∧
    Keyed.Groups.Runs req (methods x) h (Keyed.Groups.start x.mode) out

def evaluate (x : Exercise) : Option Unit := do
  let out ← drive x
  guard (decide (out.heap.extra.poison = false))
  let u ← finish x.mode out.heap out.rows x.expected out.result
  verify x.mode out.heap.extra u x.checks

def Satisfied (x : Exercise) :=
  ∃ out u, Derived x out ∧ Keyed.Groups.Valid x.mode out.rows ∧
    out.heap.extra.poison = false ∧
    Completed x.mode out.heap out.rows x.expected out.result u ∧
    ∀ c, c ∈ x.checks → Observed x.mode out.heap.extra u c

def run : List Exercise → Option Unit
  | [] => some ()
  | x::xs => do
    evaluate x
    run xs

variable {m : Mode} {h : Memory} {gs : Rows} {e : Option Expected}
  {r : Objects.Completion Unit} {u : Option Output} {x : Exercise} {out other : Finished x}

theorem finish_sound (ok : finish m h gs e r = some u) : Completed m h gs e r u := by
  cases e with
  | none =>
    cases r <;> try cases ok
    obtain ⟨_,made,done⟩ := unpack ok
    cases done
    exact .normal (produced made)
  | some e =>
    cases e with
    | typeError => cases r <;> cases ok;exact .typeError
    | testError =>
      cases r with
      | throwValue v =>
        cases v <;> try cases ok
        obtain ⟨_,tag,done⟩ := unpack ok
        cases done
        exact .testError (of_decide_eq_true (guarded tag))
      | _ => cases ok

theorem drive_sound (ok : drive x = some out) : Derived x out := by
  obtain ⟨⟨_,_⟩,start,steps⟩ := unpack ok
  exact ⟨_,_,start,Keyed.Groups.run_sound steps⟩

theorem Derived.unique (left : Derived x out) (right : Derived x other) : out = other := by
  obtain ⟨_,_,first,steps⟩ := left
  obtain ⟨_,_,second,otherSteps⟩ := right
  rw [first] at second
  cases second
  exact steps.unique otherSteps

theorem evaluate_sound (ok : evaluate x = some ()) : Satisfied x := by
  obtain ⟨out,ran,more⟩ := unpack ok
  obtain ⟨_,safe,more⟩ := unpack more
  obtain ⟨_,finish,checks⟩ := unpack more
  exact ⟨_,_,drive_sound ran,out.valid,of_decide_eq_true (guarded safe),
    finish_sound finish,verify_sound checks⟩

theorem run_sound {xs : List Exercise} (ok : run xs = some ()) : ∀ x, x ∈ xs → Satisfied x := by
  induction xs with
  | nil => intro x no;cases no
  | cons _ _ ih =>
    obtain ⟨⟨⟩,first,rest⟩ := unpack ok
    intro x yes
    cases yes with
    | head => exact evaluate_sound first
    | tail _ mem => exact ih rest _ mem
end JsProof.Test262.KeyedGroup

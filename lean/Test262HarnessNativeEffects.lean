import Test262HarnessNativeRead

/-!
A matched example leaves its heap unchanged. A correctly rejected example allocates a SyntaxError, skips the fail assignment and restores the catch frame. Either mismatch exits via Error. Diagnostic message computation is unobservable on successful tests.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessNative
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def errorObject (proto : Nat) : Object := {prototype := some proto}

def raise (proto : Nat) : Action := fun h =>
  let (e,t) := h.allocate (errorObject proto)
  some (.thrown (.object e),t)

def after (expected : Bool) (h : World) :=
  if expected then h else (h.allocate (errorObject 13)).2

/-- On the negative list only a successful validation reaches fail = true.
Keep its assigned value in the try completion. -/
def body (expected : Bool) (s : Text) : Action :=
  if accepts s then
    if expected then HarnessSelf.normal else fun h => some (.normal (some (flag true)),h)
  else raise 13

def handler (expected : Bool) := TryCatch.catchAs "unused"
  (if expected then raise 5 else fun h => some (.normal none,h))

def callback (expected : Bool) (s : Text) : Action := fun h => do
  let (done,t) ← TryFlow.run .undef (body expected s) (some (handler expected)) none h
  match done with
  | .normal (some (.primitive (.flag true))) => raise 5 t
  | .normal (some .undef) => HarnessSelf.normal t
  | .thrown e => pure (.thrown e,t)
  | _ => none

theorem caught (bad : ¬ Matched s) (h : World) :
    body false s h = some (.thrown (.object h.nodes.length),after false h) ∧
    TryFlow.Execution .undef (body false s) (some (handler false)) none h
       (.normal (some .undef),after false h) := by
  have no := Bool.eq_false_iff.mpr (fun ok => bad (accepts_iff.mp ok))
  rw [body,no]
  exact ⟨rfl,TryFlow.run_iff.mp rfl⟩

theorem unexpected (no : accepts s ≠ expected) (h : World) :
    ∃ e t, callback expected s h = some (.thrown e,t) := by
  cases expected <;> cases yes : accepts s <;> first
    | exact False.elim (no yes)
    | rw [callback,body,yes]; exact ⟨_,_,rfl⟩

def Agrees (expected : Bool) (s : Text) :=
  if expected then Matched s else ¬ Matched s

theorem agrees_iff : accepts s = expected ↔ Agrees expected s := by
  cases expected with
  | true => exact accepts_iff
  | false =>
    exact ⟨fun no yes => Bool.false_ne_true (no.symm.trans (accepts_iff.mpr yes)),
      fun bad => Bool.eq_false_iff.mpr (fun yes => bad (accepts_iff.mp yes))⟩

theorem callback_iff : callback expected s h = some (.normal (some .undef),t) ↔
    Agrees expected s ∧ t = after expected h := by
  constructor
  · intro ok
    by_cases yes : accepts s = expected
    · refine ⟨agrees_iff.mp yes,?_⟩
      rw [callback,body,yes] at ok
      cases expected <;> cases ok <;> rfl
    · obtain ⟨_,_,bad⟩ := unexpected yes h
      rw [ok] at bad; cases bad
  · rintro ⟨yes,rfl⟩
    rw [callback,body,agrees_iff.mpr yes]
    cases expected <;> rfl

inductive Visits (expected : Bool) : List Text → World → World → Prop where
  | done : Visits expected [] h h
  | more (current : callback expected s h = some (.normal (some .undef),m))
      (next : Visits expected xs m t) : Visits expected (s::xs) h t

def classified (expected : Bool) (xs : List Text) :=
  xs.all (fun s => decide (accepts s = expected))

theorem classified_iff : classified expected xs = true ↔ ∃ t, Visits expected xs h t := by
  constructor
  · induction xs generalizing h with
    | nil => exact fun _ => ⟨h,.done⟩
    | cons s xs ih =>
      rw [classified,List.all_cons,Bool.and_eq_true,decide_eq_true_eq,agrees_iff]
      rintro ⟨hit,rest⟩
      obtain ⟨t,tail⟩ := ih (h:=after expected h) rest
      exact ⟨t,.more (callback_iff.mpr ⟨hit,rfl⟩) tail⟩
  · rintro ⟨t,steps⟩
    induction steps with
    | done => rfl
    | more current _ ih =>
      rw [classified,List.all_cons,Bool.and_eq_true,decide_eq_true_eq,agrees_iff]
      exact ⟨(callback_iff.mp current).1,ih⟩

theorem Visits.member (steps : Visits expected xs h t) (hit : s ∈ xs) : Agrees expected s := by
  induction steps with
  | done => cases hit
  | more head _ ih =>
    cases hit with
    | head => exact (callback_iff.mp head).1
    | tail _ inside => exact ih inside

theorem Visits.count (steps : Visits false xs h t) :
    t.nodes.length = h.nodes.length + xs.length ∧ t.extra = h.extra := by
  induction steps with
  | done => exact ⟨rfl,rfl⟩
  | more head _ ih =>
    obtain ⟨length,locals⟩ := ih
    rw [(callback_iff.mp head).2] at length locals
    refine ⟨?_,locals⟩
    rw [length,after,Heap.allocate]
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_append,List.length_cons,
      List.length_nil,Nat.zero_add,Nat.succ_add,Nat.add_succ]

theorem Visits.unchanged (steps : Visits true xs h t) : t = h := by
  induction steps with
  | done => rfl
  | more head _ ih => exact ih.trans (callback_iff.mp head).2

theorem disjoint (yes : Visits true xs h m) (no : Visits false ys m t)
    (hit : s ∈ xs) (bad : s ∈ ys) : False :=
  no.member bad (yes.member hit)

end JsProof.Test262.HarnessNative

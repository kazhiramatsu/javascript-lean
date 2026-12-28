import ObjectRegExpMatches

/-! ECMA-262 (2025) §22.2.6.11 steps 9–12. Collect result identities
before any replacement. Reuse the current RegExpExec request, including
global result[0] conversion and advancing after an empty match. A single
match stops before either observation. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpReplace
open Outcome (after Follows)
open RegExpExec (Ops Request)
open RegExpQuery (Written strictWrite zero)

structure Cursor (S : Type) where
  heap : Heap S
  rev : List ObjectId

abbrev Results := List ObjectId
abbrev Action := PostTest.Action (Completion Results)
abbrev Answer (S : Type) := Outcome S (Option ObjectId)

variable {S : Type} {ops : Ops S} {h : Heap S} {q : Request} {x y : Cursor S}

def classify (q : Request) (rev : List ObjectId) : Answer S → Action × Cursor S
  | (.normal none,h) => (.exit (.normal rev.reverse),⟨h,rev⟩)
  | (.normal (some i),h) =>
    let all := i :: rev
    let k := if q.global then PostTest.Action.again else .exit (.normal all.reverse)
    (k,⟨h,all⟩)
  | (.typeError,h) => (.exit .typeError,⟨h,rev⟩)
  | (.throwValue e,h) => (.exit (.throwValue e),⟨h,rev⟩)

def step (ops : Ops S) (q : Request) (x : Cursor S) := do
  let r ← RegExpExec.request ops q x.heap .active
  return classify q x.rev r

def Step (ops : Ops S) (q : Request) (x : Cursor S) (a : Action) (y : Cursor S) :=
  ∃ r, RegExpExec.Requested ops q x.heap .active r ∧ classify q x.rev r = (a,y)

theorem step_iff : step ops q x = some (k,y) ↔ Step ops q x k y := by
  constructor
  · intro hit
    obtain ⟨r,read,done⟩ := Assign.bind_some_iff.mp hit
    exact ⟨r,RegExpExec.request_iff.mp read,Option.some.inj done⟩
  · rintro ⟨r,read,done⟩
    rw [step,RegExpExec.request_iff.mpr read]
    exact congrArg some done

theorem next (yes : Step ops q x .again y) :
    q.global = true ∧ ∃ i, y.rev = i :: x.rev := by
  obtain ⟨⟨code,t⟩,_,eq⟩ := yes
  cases code with
  | typeError | throwValue => cases eq
  | normal result =>
    cases result with
    | none => cases eq
    | some i =>
      rw [classify] at eq
      dsimp only at eq
      split at eq
      next yes => cases eq;exact ⟨yes,i,rfl⟩
      next => cases eq

theorem stopped (ok : Step ops q x (.exit (.normal results)) y) :
    results = y.rev.reverse := by
  obtain ⟨⟨code,t⟩,_,eq⟩ := ok
  cases code with
  | typeError | throwValue => cases eq
  | normal result =>
    cases result with
    | none => cases eq;rfl
    | some i =>
      rw [classify] at eq
      dsimp only at eq
      split at eq <;> cases eq
      rfl

theorem order (done : PostTest.Within (Step ops q) fuel x (.normal results) y) :
    results = y.rev.reverse := by
  induction fuel generalizing x with
  | zero => cases done
  | succ n ih =>
    cases done with
    | stop atEnd => exact stopped atEnd
    | next _ rest => exact ih rest

def loop (ops : Ops S) (q : Request) (fuel : Nat) (h : Heap S) :
    Option (Outcome S Results) := do
  let (code,y) ← PostTest.run (step ops q) fuel ⟨h,[]⟩
  return (code,y.heap)

def Collected (ops : Ops S) (q : Request) (fuel : Nat) (h : Heap S)
    (out : Outcome S Results) :=
  ∃ c y, PostTest.Within (Step ops q) fuel ⟨h,[]⟩ c y ∧ (c,y.heap) = out

theorem loop_iff : loop ops q fuel h = some out ↔ Collected ops q fuel h out := by
  constructor
  · intro hit
    obtain ⟨⟨c,y⟩,ran,done⟩ := Assign.bind_some_iff.mp hit
    exact ⟨c,y,(PostTest.within_iff step_iff).mp ran,Option.some.inj done⟩
  · rintro ⟨c,y,ran,eq⟩
    rw [loop,(PostTest.within_iff step_iff).mpr ran]
    exact congrArg some eq

def scan (ops : Ops S) (q : Request) (fuel : Nat) (h : Heap S) :=
  if q.global then
    after (strictWrite ops h q.receiver zero) fun _ => loop ops q fuel
  else loop ops q fuel h

def Scanned (ops : Ops S) (q : Request) (fuel : Nat) (h : Heap S) (out : Outcome S Results) :=
  if q.global then
    Follows (Written ops h q.receiver zero) (fun _ => Collected ops q fuel) out
  else Collected ops q fuel h out

theorem scan_iff : scan ops q fuel h = some out ↔ Scanned ops q fuel h out := by
  unfold scan Scanned
  split
  · exact Outcome.after_iff (fun _ => RegExpQuery.strict_iff) fun _ _ => loop_iff
  · exact loop_iff

theorem miss (hit : RegExpExec.Executes ops h q.receiver q.subject (.normal none,t)) :
    loop ops q (fuel+1) h = some (.normal [],t) :=
  loop_iff.mpr ⟨_,⟨t,[]⟩,.stop ⟨_,.active (.normal hit .absent),rfl⟩,rfl⟩

theorem single (no : q.global = false)
    (hit : RegExpExec.Executes ops h q.receiver q.subject (.normal (some i),t)) :
    scan ops q (fuel+1) h = some (.normal [i],t) := by
  rw [scan,no,ite_eq_right (by decide)]
  refine loop_iff.mpr ⟨_,⟨t,[i]⟩,.stop ⟨_,RegExpExec.single no hit,?_⟩,rfl⟩
  rw [classify,no]
  rfl

end JsProof.Objects.RegExpReplace

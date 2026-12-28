import Test262KeyIterationExtract

/-! Separate the loop's enumeration from its observations. The admitted
reads are immutable, so the same key stream serves all iterations.
A matched property terminates the assertions at the first break. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.KeyIteration
open Objects
open Values (Text)

inductive Test where
  | avoid (value : Text)
  | find (value : Text) (wanted : Bool)
  | decimal (compareKey : Bool) (count : Nat)
  | copied
  deriving Repr, Lean.ToExpr

inductive Goal where
  | loop (ownOnly : Bool) (test : Test)
  | first (length : Nat) (value : Text)
  deriving Repr, Lean.ToExpr

def Goal.copies : Goal → Bool
  | .loop _ .copied => true
  | _ => false

def text (s : Text) : V := .primitive (.text s)

def Test.final : Test → Bool
  | .find _ expected => !expected
  | _ => true

structure View where
  heap : World
  result : ObjectId
  temp : Option ObjectId
  ownOnly : Bool

def advance (v : View) (name : Text) (op : Test) : Option (Option Test) := do
  let k := Key.string name
  if v.ownOnly && !owns v.heap v.result k then return some op
  if let .decimal true count := op then
    guard (decide (count < 9007199254740991))
    guard (decide (name = NumberText.digits count))
    return some (.decimal true (count+1))
  let actual ← read v.heap v.result k
  match op with
  | .avoid value =>
    guard (decide (actual ≠ text value))
    return some op
  | .find value expected =>
    if decide (actual = text value) then
      guard expected
      return none
    return some op
  | .decimal index count =>
    let selected := if index then text name else actual
    guard (decide (count < 9007199254740991))
    guard (decide (selected = text (NumberText.digits count)))
    return some (.decimal index (count+1))
  | .copied =>
    let i ← v.temp
    let other ← read v.heap i k
    guard (decide (actual = other))
    return some .copied

def scan (v : View) (op : Test) : List Text → Bool
  | [] => op.final
  | k::ks =>
    match advance v k op with
    | none => false
    | some none => true
    | some (some next) => scan v next ks

inductive Observed (v : View) : Test → List Text → Prop where
  | done : op.final = true → Observed v op []
  | stop : advance v k op = some none → Observed v op (k::ks)
  | next : advance v k op = some (some after) → Observed v after ks → Observed v op (k::ks)

theorem scan_iff {v : View} {op : Test} {ks} :
    scan v op ks = true ↔ Observed v op ks := by
  induction ks generalizing op with
  | nil =>
    constructor
    · exact Observed.done
    · intro proof; cases proof with | done last => exact last
  | cons k rest ih =>
    rw [scan]
    constructor
    · intro ok
      cases step : advance v k op with
      | none => rw [step] at ok;cases ok
      | some next =>
        cases next with
        | none => exact .stop step
        | some => rw [step] at ok; exact .next step (ih.mp ok)
    · intro proof
      cases proof with
      | stop step => rw [step]
      | next step tail => rw [step]; exact ih.mpr tail

def observe (h : World) (j : ObjectId) (temp : Option ObjectId) : Goal → Bool
  | .loop ownOnly op =>
    match ForIn.run ForIn.still 160 h (ForIn.start j) with
    | none => false
    | some (names,_) => scan ⟨h,j,temp,ownOnly⟩ op names
  | .first length value =>
    decide (read h j Assign.lengthKey = some (.primitive (.number (.ofNat length)))) &&
      decide (read h j (Assign.indexKey 0) = some (text value))

def Observations (h : World) (j : ObjectId) (temp : Option ObjectId) : Goal → Prop
  | .loop ownOnly op =>
    ∃ names, ForIn.Walk ForIn.still h (ForIn.start j) names h ∧
      Observed ⟨h,j,temp,ownOnly⟩ op names
  | .first length value =>
    Objects.Get invoke h j Assign.lengthKey (.object j) h.nodes.length
      (.normal (.primitive (.number (.ofNat length))),h) ∧
    Objects.Get invoke h j (Assign.indexKey 0) (.object j) h.nodes.length (.normal (text value),h)

theorem observed {h : World} {j temp goal} (ok : observe h j temp goal = true) :
    Observations h j temp goal := by
  cases goal with
  | first length value =>
    obtain ⟨yes,done⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨read_iff.mp (of_decide_eq_true yes),read_iff.mp (of_decide_eq_true done)⟩
  | loop ownOnly op =>
    rw [observe] at ok
    cases ran : ForIn.run ForIn.still 160 h (ForIn.start j) with
    | none => rw [ran] at ok; cases ok
    | some pair =>
      obtain ⟨ks,t⟩ := pair
      rw [ran] at ok
      have walk := ForIn.sound ran
      have same : t = h := walk.unchanged
      subst t
      exact ⟨ks,walk,scan_iff.mp ok⟩

end JsProof.Test262.KeyIteration

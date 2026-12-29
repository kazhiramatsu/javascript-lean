import Test262JSONReviverHeap
import Test262JSONDirect

/-! Closed callbacks for JSON.parse. A recording callback appends
the current key to a private dense array and returns the captured
value. A throwing callback constructs a fresh Test262Error. The
only observable part of that allocation here is its identity.
The log stores the array in reverse chronological order. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONReviver
open Objects
open Values (Text)
open GeneratorMeta (V Store)

variable {S : Type}

def initial (input : Store) (extra : S) : Heap S := ⟨input.nodes,extra⟩

def rootRun (body : Text) (extra : S) (make : Store → Reviver.Ops S)
    (observe : V → Outcome S V → Bool) : Bool :=
  match JSONGrammar.parseText body with
  | some (.normal root input) =>
    (Reviver.start (make input) 64 .es2025 0 (initial input extra) root).any (observe root)
  | _ => false

def Execution (body : Text) (extra : S) (make : Store → Reviver.Ops S)
    (observe : V → Outcome S V → Prop) : Prop :=
  ∃ root input out, JSONGrammar.Parsed body (.normal root input) ∧ JSONHeap.Created input ∧
    Reviver.Both (make input) 64 0 (initial input extra) root out ∧ observe root out

theorem execution {body : Text} {extra : S} {make : Store → Reviver.Ops S}
    {f : V → Outcome S V → Bool} {P : V → Outcome S V → Prop}
    (free : ∀ input, Reviver.Independent (make input))
    (valid : ∀ {root out}, f root out = true → P root out)
    (ok : rootRun body extra make f = true) : Execution body extra make P := by
  unfold rootRun at ok
  cases raw : JSONGrammar.parseText body with
  | none => rw [raw] at ok; cases ok
  | some result =>
    rw [raw] at ok
    cases result with
    | typeError | syntaxError => cases ok
    | normal root input =>
      dsimp only at ok
      cases run : Reviver.start (make input) 64 .es2025 0 (initial input extra) root with
      | none => rw [run] at ok; cases ok
      | some out =>
        rw [run] at ok
        obtain ⟨validText,meaning⟩ := JSONGrammar.parsed_text raw
        exact ⟨root,input,out,.normal validText meaning,JSONHeap.created meaning,
          (Reviver.both_iff (free input)).mp run,valid ok⟩

structure Program where
  source : Text
  expected : Option (List Text)
  deriving Repr, Lean.ToExpr

abbrev Names := List Text

def Program.ordered (p : Program) := p.expected.isSome

def call (ordered : Bool) : Handler Names := fun h _ key v =>
  if ordered then
    if h.extra.length < 4294967295 then some (.normal v,{ h with extra := key :: h.extra })
    else none
  else
    let (e,t) := h.allocate {}
    some (.throwValue (.object e),t)

theorem recorded (h : Heap Names) (i : ObjectId) (key : Text) (v : V)
    (safe : h.extra.length < 4294967295) :
    ∃ after, call true h i key v = some (.normal v,after) ∧
      after.nodes = h.nodes ∧ after.extra.reverse = h.extra.reverse ++ [key] := by
  unfold call
  dsimp only
  rw [ite_eq_left safe]
  exact ⟨_,rfl,rfl,List.reverse_cons⟩

theorem fresh_error (h : Heap Names) (i : ObjectId) (key : Text) (v : V) :
    call false h i key v =
      some (.throwValue (.object h.nodes.length),{h with nodes := h.nodes ++ [{}]}) := rfl

def noGetters : Calls S := fun _ _ _ s => (.typeError,s)

def world (p : Program) (input : Store) :=
  ordinary input noGetters (call p.ordered)

def result (expected : Option Names) (root : V) : Outcome Names V → Bool
  | (.normal v,h) => expected.any fun names =>
    decide (root = v) && decide (h.extra.reverse = names)
  | (.throwValue (.object i),h) =>
    expected.isNone && decide (i+1 = h.nodes.length) && h.extra.isEmpty
  | _ => false

inductive Observed : Option Names → V → Outcome Names V → Prop where
  | order (eq : h.extra.reverse = names) : Observed (some names) root (.normal root,h)
  | error (last : i+1 = h.nodes.length) : Observed none root (.throwValue (.object i),h)

theorem observed {expected root out} (ok : result expected root out = true) :
    Observed expected root out := by
  obtain ⟨c,h⟩ := out
  cases c with
  | normal v =>
    cases expected with
    | none => cases ok
    | some names =>
      obtain ⟨same,keys⟩ := Bool.and_eq_true_iff.mp ok
      cases of_decide_eq_true same
      exact .order (of_decide_eq_true keys)
  | typeError => cases ok
  | throwValue v =>
    cases v with
    | primitive | symbol => cases ok
    | object i =>
      cases expected with
      | some => cases ok
      | none =>
        have last := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
        exact .error (of_decide_eq_true last)

def check (p : Program) : Bool := rootRun p.source [] (world p) (result p.expected)

def Verified (p : Program) := Execution p.source [] (world p) (Observed p.expected)

theorem verified {p} (ok : check p = true) : Verified p :=
  execution (fun input => independent input noGetters (call p.ordered)) observed ok

end JsProof.Test262.JSONReviver

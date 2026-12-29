import ObjectIteratorProposalNumbers
import ObjectIteratorGate

/-! The valid branch captures next exactly once. The invalid branch
never reads next. It closes the object with a pending exception, even
when looking up return itself throws. Validation is independent of
all conversion hooks. Reuse the existing IteratorClose and capture gate. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Iteration.Proposal
open Assignment.Closing (invoke returnKey)
open Guard (Context Check Prepared after After after_iff)
variable {S : Type}

def Plan.limit : Plan → Guard.Limit
  | .search _ n => n
  | .chunks n | .windows n _ => .finite n

def gate (c : Context S) (h : Heap S) : Verdict → Check S
  | .accept p => (.normal (some p.limit),h)
  | .reject .typeError => (.typeError,h)
  | .reject .rangeError => (.throwValue (c.rangeError h).1,(c.rangeError h).2)

def start (c : Context S) (h : Heap S) (request : Request) : Value → Option (Prepared S)
  | .object i => after c i (gate c h (validate request))
  | _ => some (.typeError,h)

inductive Started (c : Context S) (h : Heap S) (request : Request) :
    Value → Prepared S → Prop where
  | primitive : Started c h request (.primitive d) (.typeError,h)
  | symbol : Started c h request (.symbol k) (.typeError,h)
  | object : After c i (gate c h (validate request)) out →
      Started c h request (.object i) out

variable {c : Context S} {h t : Heap S} {r : Request} {self : Value}
  {i : ObjectId} {out : Prepared S}

theorem start_iff : start c h r self = some out ↔ Started c h r self out := by
  constructor
  · intro ok
    cases self with
    | primitive => cases ok; exact .primitive
    | symbol => cases ok; exact .symbol
    | object => exact .object (after_iff.mp ok)
  · intro ok
    cases ok with
    | primitive | symbol => rfl
    | object done => exact after_iff.mpr done

theorem deterministic {other : Prepared S} (a : Started c h r self out)
    (b : Started c h r self other) : out = other :=
  Option.some.inj ((start_iff.mpr a).symm.trans (start_iff.mpr b))

theorem receiver_first (primitive : ∀ j, self ≠ .object j) :
    start c h r self = some (.typeError,h) := by
  cases self with
  | primitive | symbol => rfl
  | object j => exact False.elim (primitive j rfl)

theorem type_closed {got : Outcome S Value}
    (bad : validate r = .reject .typeError)
    (read : Get c.hooks.call h i returnKey (.object i) h.nodes.length got) :
    start c h r (.object i) = some (.typeError,(invoke c.hooks i got).2) := by
  rw [start,bad,gate]
  exact after_iff.mpr (.invalid ⟨_,read,rfl⟩)

theorem range_closed {e : Value} {got : Outcome S Value}
    (bad : validate r = .reject .rangeError)
    (made : c.rangeError h = (e,t))
    (read : Get c.hooks.call t i returnKey (.object i) t.nodes.length got) :
    start c h r (.object i) = some (.throwValue e,(invoke c.hooks i got).2) := by
  rw [start,bad,gate,made]
  exact after_iff.mpr (.thrown ⟨_,read,rfl⟩)

theorem captured {p : Plan} {got : Outcome S Record}
    (ok : validate r = .accept p)
    (read : Captured c.hooks h i got) :
    start c h r (.object i) = some (got.map (fun record => (some p.limit,record))) := by
  rw [start,ok,gate]
  exact after_iff.mpr (.captured read)

theorem opens_only_after_validation {k fn j}
    (ok : Started c h r (.object i) (.normal (k,⟨j,fn⟩),t)) :
    ∃ p, validate r = .accept p ∧ k = some p.limit ∧ j = i ∧
      Get c.hooks.call h i Keyed.Constructor.nextKey (.object i) h.nodes.length (.normal fn,t) := by
  have exec := start_iff.mpr ok
  rw [start] at exec
  cases val : validate r with
  | reject fault =>
    rw [val] at exec
    cases fault with
    | typeError | rangeError =>
      obtain ⟨_,_,impossible⟩ := Assignment.Closing.close_iff.mp exec
      cases impossible
  | accept p =>
    rw [val,gate,after] at exec
    obtain ⟨_,read,done⟩ := Assign.map_some exec
    obtain ⟨⟨res,u⟩,get,eq⟩ := direct_iff.mp read
    rw [← eq] at done
    cases res with
    | normal => cases done; exact ⟨p,rfl,rfl,rfl,get⟩
    | _ => cases done

end JsProof.Objects.Iteration.Proposal

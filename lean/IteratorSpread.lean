import Init

/-! Synchronous iterator acquisition and expansion. ECMA-262 (2025)
§§7.4.3–4, 7.4.9–10, 13.2.4 and 13.3.8. Method lookup, invocation,
NextMethod capture, and each of the three IteratorStepValue operations
are separate effect boundaries. Values already accumulated before a
throw remain in the trace and are never delivered to a callee. -/
set_option backward.match.sparseCases false

namespace JsProof.Spread

abbrev Reply (S E A : Type) := Except E A × S

-- GetMethod includes the missing-method check. Iterator creation and
-- next(...) include the object-result checks. Done includes ToBoolean.
structure Ops (S E M I R A : Type) where
  method : S → Reply S E M
  iterator : S → M → Reply S E I
  capture : S → I → Reply S E M
  advance : S → I → M → Reply S E R
  done : S → R → Reply S E Bool
  value : S → R → Reply S E A

inductive Access where
  | method | iterator | capture | advance | done | value
  deriving Repr, DecidableEq

inductive End (E : Type) where
  | exhausted
  | abrupt (access : Access) (error : E)
  deriving Repr, DecidableEq

structure Receipt (S E A : Type) where
  exit : End E
  state : S
  items : List A
  deriving Repr, DecidableEq

structure Record (I M : Type) where
  iterator : I
  method : M

inductive Start (S E I M : Type) where
  | ready (record : Record I M) (state : S)
  | failed (whereAt : Access) (error : E) (state : S)

inductive Move (S E A : Type) where
  | stop (status : End E) (state : S)
  | item (x : A) (state : S)

variable {S E M I R A : Type}

def acquire (ops : Ops S E M I R A) (s : S) : Start S E I M :=
  match ops.method s with
  | (.error e,s₁) => .failed .method e s₁
  | (.ok fn,s₁) =>
    match ops.iterator s₁ fn with
    | (.error e,s₂) => .failed .iterator e s₂
    | (.ok i,s₂) =>
      match ops.capture s₂ i with
      | (.error e,s₃) => .failed .capture e s₃
      | (.ok next,s₃) => .ready ⟨i,next⟩ s₃

def stepValue (ops : Ops S E M I R A) (r : Record I M) (s : S) : Move S E A :=
  match ops.advance s r.iterator r.method with
  | (.error e,s₁) => .stop (.abrupt .advance e) s₁
  | (.ok result,s₁) =>
    match ops.done s₁ result with
    | (.error e,s₂) => .stop (.abrupt .done e) s₂
    | (.ok true,s₂) => .stop .exhausted s₂
    | (.ok false,s₂) =>
      match ops.value s₂ result with
      | (.error e,s₃) => .stop (.abrupt .value e) s₃
      | (.ok x,s₃) => .item x s₃

def Receipt.prepend (x : A) (r : Receipt S E A) : Receipt S E A :=
  {r with items := x :: r.items}

def collect (ops : Ops S E M I R A) (r : Record I M) (s : S) :
    Nat → Option (Receipt S E A)
  | 0 => none
  | fuel+1 =>
    match stepValue ops r s with
    | .stop status final => some ⟨status,final,[]⟩
    | .item x next => (collect ops r next fuel).map (Receipt.prepend x)

def expand (ops : Ops S E M I R A) (s : S) (fuel : Nat) : Option (Receipt S E A) :=
  match acquire ops s with
  | .failed whereAt error final => some ⟨.abrupt whereAt error,final,[]⟩
  | .ready r next => collect ops r next fuel

-- The relation is unbounded. Exactly one terminal step follows the
-- finite sequence of yielded values.
inductive Visits (ops : Ops S E M I R A) (r : Record I M) : S → Receipt S E A → Prop where
  | stop : stepValue ops r s = .stop status final → Visits ops r s ⟨status,final,[]⟩
  | item : stepValue ops r s = .item x next → Visits ops r next rest →
      Visits ops r s (rest.prepend x)

inductive Expands (ops : Ops S E M I R A) (s : S) : Receipt S E A → Prop where
  | failed : acquire ops s = .failed phase e final → Expands ops s ⟨.abrupt phase e,final,[]⟩
  | ready : acquire ops s = .ready r next → Visits ops r next out → Expands ops s out

variable {ops : Ops S E M I R A} {r : Record I M} {s : S}
  {out other : Receipt S E A} {fuel more : Nat}

theorem Visits.run (steps : Visits ops r s out) (enough : out.items.length < fuel) :
    collect ops r s fuel = some out := by
  induction steps generalizing fuel with
  | stop hit =>
    cases fuel with
    | zero => cases enough
    | succ => rw [collect,hit]
  | item hit _ ih =>
    cases fuel with
    | zero => cases enough
    | succ n =>
      rw [collect,hit]
      dsimp only
      rw [ih (Nat.lt_of_succ_lt_succ enough)]
      rfl

theorem collect_iff :
    collect ops r s fuel = some out ↔ Visits ops r s out ∧ out.items.length < fuel := by
  refine ⟨?_,fun h => h.1.run h.2⟩
  intro ran
  induction fuel generalizing s out with
  | zero => cases ran
  | succ fuel ih =>
    rw [collect] at ran
    cases hit : stepValue ops r s with
    | stop status final =>
      rw [hit] at ran
      cases ran
      exact ⟨.stop hit,Nat.zero_lt_succ _⟩
    | item x next =>
      rw [hit] at ran
      dsimp only at ran
      cases tail : collect ops r next fuel with
      | none => rw [tail] at ran; cases ran
      | some rest =>
        rw [tail] at ran
        cases ran
        obtain ⟨steps,small⟩ := ih tail
        exact ⟨.item hit steps,Nat.succ_lt_succ small⟩

theorem Expands.run (steps : Expands ops s out) (enough : out.items.length < fuel) :
    expand ops s fuel = some out := by
  cases steps with
  | failed hit => rw [expand,hit]
  | ready hit visit => rw [expand,hit]; exact visit.run enough

theorem expand_sound (ok : expand ops s fuel = some out) : Expands ops s out := by
  rw [expand] at ok
  cases hit : acquire ops s with
  | failed whereAt e final => rw [hit] at ok; cases ok; exact .failed hit
  | ready record next =>
    rw [hit] at ok
    exact .ready hit (collect_iff.mp ok).1

theorem expand_iff : (∃ fuel, expand ops s fuel = some out) ↔ Expands ops s out :=
  ⟨fun ⟨_,ran⟩ => expand_sound ran,
    fun steps => ⟨out.items.length+1,steps.run (Nat.lt_succ_self _)⟩⟩

theorem Expands.deterministic (a : Expands ops s out) (b : Expands ops s other) : out = other := by
  exact Option.some.inj ((a.run (Nat.lt_succ_of_le (Nat.le_add_right _ other.items.length))).symm.trans
    (b.run (Nat.lt_succ_of_le (Nat.le_add_left _ out.items.length))))

theorem expand_mono (ok : expand ops s fuel = some out) (enough : fuel ≤ more) :
    expand ops s more = some out := by
  rw [expand] at ok ⊢
  cases hit : acquire ops s with
  | failed => rw [hit] at ok; exact ok
  | ready r next =>
    rw [hit] at ok
    obtain ⟨steps,small⟩ := collect_iff.mp ok
    exact steps.run (Nat.lt_of_lt_of_le small enough)

end JsProof.Spread

import Correspondence

/- A partial specification is an error, never a JS exception. The contract
   reads only argument values, so its postcondition is single-valued. -/
set_option backward.match.sparseCases false

namespace JsProof

abbrev Args := List Value

def atIndex {α} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i+1 => atIndex xs i

def interpret (vs : Args) : Formula → Option Value
  | .lit v => some v
  | .arg i => atIndex vs i
  | .ne l r => match interpret vs l, interpret vs r with
    | some x, some y => some (.boolean (!(x.eqv y)))
    | _, _ => none
  | .add l r => match interpret vs l, interpret vs r with
    | some (.big x), some (.big y) => some (.big (x + y))
    | _, _ => none
  | .sub l r => match interpret vs l, interpret vs r with
    | some (.big x), some (.big y) => some (.big (x - y))
    | _, _ => none
  | .mul l r => match interpret vs l, interpret vs r with
    | some (.big x), some (.big y) => some (.big (x * y))
    | _, _ => none
  | .truncDiv l r => match interpret vs l, interpret vs r with
    | some (.big x), some (.big y) =>
      if y = 0 then none else some (.big (Int.tdiv x y))
    | _, _ => none
  | .ite c a b => match interpret vs c with
    | some (.boolean true) => interpret vs a
    | some (.boolean false) => interpret vs b
    | _ => none

def condition (f : Function) (vs : Args) : Option Bool :=
  match interpret vs f.pre with
  | some (.boolean b) => some b
  | _ => none

def expected (f : Function) (vs : Args) : Option Completion :=
  match f.post with
  | .ret x => (interpret vs x).map Completion.ret
  | .rangeError => some .rangeError

def Typed (f : Function) (vs : Args) := vs.map Value.kind = f.domain

def Admits (f : Function) (vs : Args) := Typed f vs ∧ condition f vs = some true

def Allowed (p : Program) (call : Invocation) : Prop :=
  match lookup p call.name with
  | none => False
  | some f => Admits f call.args

def AllAllowed (p : Program) : History → Prop
  | [] => True
  | c :: cs => Allowed p c ∧ AllAllowed p cs

def CallsRespect (p : Program) (s : State) : Prop :=
  ∀ t, Path p s t → ∀ c ∈ t.history, Allowed p c

-- Every state transition in this grammar is internal. The host is an
-- arbitrary potential responder, with no primitive in this fragment to
-- request its services. History contains internal calls, never host events.
abbrev Host (W : Type) := W → String → W × Value

inductive Reach (p : Program) {W : Type} (host : Host W) (s : State) (initial : W) :
    State → W → List String → Prop where
  | start : Reach p host s initial s initial []
  | step : Reach p host s initial t w events → Step p t u →
      Reach p host s initial u w events

variable {p : Program} {s t : State} {c d : Completion} {tr tr' : History}
  {W : Type} {host : Host W} {initial world : W} {events : List String}

theorem isolation (h : Reach p host s initial t world events) : world = initial ∧ events = [] := by
  induction h with
  | start => exact ⟨rfl, rfl⟩
  | step _ _ ih => exact ih

private theorem snoc (path : Path p s t) (last : Step p t u) : Path p s u := by
  induction path with
  | refl => exact .more last .refl
  | more first _ rest => exact .more first (rest last)

private theorem erase_host (h : Reach p host s initial t world events) : Path p s t := by
  induction h with
  | start => exact .refl
  | step _ last ih => exact snoc ih last

private theorem extend (path : Path p s t) (reached : Reach p host base initial s world events) :
    Reach p host base initial t world events := by
  induction path with
  | refl => exact reached
  | more step _ ih => exact ih (.step reached step)

theorem reproduce (h : Exec p s c tr) (h₁ : Host W) (w : W) :
    Reach p h₁ s w (.resume c [] tr) w [] := extend h .start

theorem independence {W' : Type} {h' : Host W'} {w' u' : W'} {ev' : List String}
    (a : Reach p host s initial (.resume c [] tr) world events)
    (b : Reach p h' s w' (.resume d [] tr') u' ev') : c = d ∧ tr = tr' :=
  deterministic (erase_host a) (erase_host b)

private theorem allowed_mem (ok : AllAllowed p tr) (inFinal : inv ∈ tr) : Allowed p inv := by
  induction tr with
  | nil => contradiction
  | cons hd tl ih =>
    rcases List.mem_cons.mp inFinal with h | h
    · subst inv; exact ok.1
    · exact ih ok.2 h

theorem respect_prefixes (finished : Exec p s c tr) (ok : AllAllowed p tr) : CallsRespect p s := by
  intro t path inv mem
  have inFinal : inv ∈ tr := history_mono (prefix_exec path finished) mem
  exact allowed_mem ok inFinal

def Total (f : Function) :=
  (∃ vs, Admits f vs) ∧
  (∀ vs, Typed f vs → ∃ b, condition f vs = some b) ∧
  (∀ vs, Admits f vs → ∃ out, expected f vs = some out)

theorem unique_post {f : Function} {vs : Args}
    (a : expected f vs = some c) (b : expected f vs = some d) : c = d :=
  Option.some.inj (a.symm.trans b)

-- The specification of correctness is phrased in terms of the relation.
-- It does not mention the interpreter, search strategy or proof budget.
def Valid (p : Program) (f : Function) :=
  Total f ∧ ∀ vs, Admits f vs →
    CallsRespect p (start f vs) ∧
    ∃ out calls, expected f vs = some out ∧ Exec p (start f vs) out calls ∧
      ∀ (W : Type) (h : Host W) (w : W), Reach p h (start f vs) w (.resume out [] calls) w []

def Counterexample (p : Program) (f : Function) (vs : Args) (actual : Completion) :=
  Admits f vs ∧ (∃ calls, Exec p (start f vs) actual calls) ∧ expected f vs ≠ some actual

theorem refute {f : Function} {vs : Args} (h : Counterexample p f vs c) : ¬ Valid p f := by
  rintro ⟨_, all⟩
  obtain ⟨pre, ⟨_, exec⟩, bad⟩ := h
  obtain ⟨_, _, _, post, other, _⟩ := all vs pre
  exact bad ((deterministic other exec).1 ▸ post)

end JsProof

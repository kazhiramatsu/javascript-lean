import ObjectStringSearchPlan

/-! Characterization of every successful search, in both directions.
The trace distinguishes absence of a regexp or position request from
a request that yields a falsy value without changing the heap. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Search
open Values (Text Datum Number)

def Probed (m : Search) (ops : Ops S) (h : Heap S) (v : Value) (t : Heap S)
    (seen : List Event) : Prop :=
  if m.guarded then
    ops.isRegExp h v = some (.normal false,t) ∧ seen = [.regexp v (.normal false)]
  else h = t ∧ seen = []

def Computed (m : Search) (ops : Ops S) (h : Heap S) (s q : Text) (p : Value)
    (d : Datum) (final : Heap S) (events : List Event) : Prop :=
  match m.skip p with
  | some n => d = m.answer s q n ∧ final = h ∧ events = []
  | none => ∃ n, toNumber ops h p = some (.normal n,final) ∧
      d = m.answer s q n ∧ events = [.number p (.normal n)]

variable {ops : Ops S} {h final : Heap S} {d : Datum} {events : List Event}

theorem position_iff (m : Search) (s q : Text) (p : Value) :
    (m.position s q p).run ops h = some ⟨.normal d,final,events⟩ ↔
    m.Computed ops h s q p d final events := by
  rw [position,Computed]
  cases m.skip p with
  | some n =>
    constructor
    · intro ok;cases ok;exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨rfl,rfl,rfl⟩;rfl
  | none =>
    constructor
    · intro ok
      obtain ⟨n,t,tail,converted,done,rfl⟩ := normal_ask_iff.mp ok
      cases done
      exact ⟨n,converted,rfl,rfl⟩
    · rintro ⟨n,converted,rfl,rfl⟩
      exact normal_ask_iff.mpr ⟨n,final,[],converted,rfl,rfl⟩

theorem probe_iff (m : Search) (s : Text) (v p : Value) :
    (m.probe v p s).run ops h = some ⟨.normal d,final,events⟩ ↔
    ∃ t first rest, m.Probed ops h v t first ∧
      (m.query s v p).run ops t = some ⟨.normal d,final,rest⟩ ∧ events = first ++ rest := by
  rw [probe]
  split
  next yes =>
    constructor
    · intro ok
      obtain ⟨isRegex,t,rest,read,tail,rfl⟩ := normal_ask_iff.mp ok
      cases isRegex with
      | true => cases tail
      | false =>
        refine ⟨t,[.regexp v (.normal false)],rest,?_,tail,rfl⟩
        rw [Probed,ite_eq_left yes]
        exact ⟨read,rfl⟩
    · rintro ⟨t,first,rest,probed,tail,rfl⟩
      rw [Probed,ite_eq_left yes] at probed
      obtain ⟨read,rfl⟩ := probed
      exact normal_ask_iff.mpr ⟨false,t,rest,read,tail,rfl⟩
  next no =>
    constructor
    · intro ok
      refine ⟨h,[],events,?_,ok,rfl⟩
      rw [Probed,ite_eq_right no]
      exact ⟨rfl,rfl⟩
    · rintro ⟨t,first,rest,probed,tail,rfl⟩
      rw [Probed,ite_eq_right no] at probed
      obtain ⟨rfl,rfl⟩ := probed
      exact tail

theorem normal_iff (m : Search) (x : Value) (args : List Value) :
    m.run ops h x args = some ⟨.normal d,final,events⟩ ↔
      nullish x = false ∧ ∃ s t u q w before after,
        toText ops h x = some (.normal s,t) ∧
        m.Probed ops t (firstArg args) u before ∧
        toText ops u (firstArg args) = some (.normal q,w) ∧
        m.Computed ops w s q (secondArg args) d final after ∧
        events = .text x (.normal s) :: (before ++ .text (firstArg args) (.normal q) :: after) := by
  rw [run,plan]
  split
  next bad =>
    refine ⟨fun ok => (by cases ok),fun yes => ?_⟩
    exact False.elim (Bool.noConfusion (bad.symm.trans yes.1))
  next good =>
    constructor
    · intro ok
      obtain ⟨s,t,rest,recv,tail,rfl⟩ := normal_ask_iff.mp ok
      obtain ⟨u,first,more,probed,query,rfl⟩ := (probe_iff ..).mp tail
      obtain ⟨q,w,last,converted,done,rfl⟩ := normal_ask_iff.mp query
      exact ⟨Bool.eq_false_iff.mpr good,s,t,u,q,w,first,last,recv,probed,converted,
        (position_iff ..).mp done,rfl⟩
    · rintro ⟨_,s,t,u,q,w,first,last,recv,probed,converted,computed,rfl⟩
      refine normal_ask_iff.mpr ⟨s,t,_,recv,?_,rfl⟩
      refine (probe_iff ..).mpr ⟨u,first,_,probed,?_,rfl⟩
      exact normal_ask_iff.mpr ⟨q,w,last,converted,(position_iff ..).mpr computed,rfl⟩

end JsProof.Objects.Strings.Search

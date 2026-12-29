import Test262TemporalRowsEval

/-!
The destructured parameter cells are mutable, while a for-of creates
a new immutable monthCode and a receiver in its temporal dead zone.
Both the binding and the original duration lookup have to supply the
same value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRows
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars OptionAt)
open TemporalBoundary (Host Live Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State seek storedDuration Scope)
open TemporalSeries (Row)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u : World S}
  {a b h : Calendars} {l : Loop} {x : Entry} {k : Key} {strict : Bool}

def Parameters (strict : Bool) (target : Object) (v : V) (x : Row) :=
  ∃ a b d f g h : Env,
    (Env.mk target []).declare (.script strict) (key "months") .mutable = some a ∧
    a.declare (.script strict) (key "month") .mutable = some b ∧
    b.declare (.script strict) (key "monthCode") .mutable = some d ∧
    d.initialize (key "months") v = some f ∧
    f.initialize (key "month") x.number = some g ∧
    g.initialize (key "monthCode") x.text = some h ∧
    h.read (.script strict) (key "months") = some v ∧
    h.read (.script strict) (key "month") = some x.number ∧
    h.read (.script strict) (key "monthCode") = some x.text

theorem parameters (strict : Bool) (target : Object) (v : V) (x : Row) :
    Parameters strict target v x := by
  cases strict <;> exact ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def pending (e : Env) (k : Key) := e.push k ⟨none,false⟩
def codeKey := key "monthCode"

theorem waiting (e : Env) (k : Key) : Pending (pending e k) [k] := by
  refine ⟨by simp [TemporalDay.unique],?_⟩
  intro q h
  cases h with
  | head => exact TopLevel.find_head _ _ _
  | tail _ h => cases h

theorem pushState (s : State r c st e w a) (free : seek k st.refs = none) :
    State r c st (pending e k) w a := by
  refine ⟨s.live,?_⟩
  intro q i read
  have ne : k ≠ q := by
    intro eq
    subst q
    rw [free] at read
    contradiction
  obtain ⟨v,hb,rep⟩ := s.prior read
  exact ⟨v,(TopLevel.find_other _ ne _).trans hb,rep⟩

theorem scope (l : Loop) (x : Entry) (st : Store) (e : Env) :
    Scope (snapshot st) e (l.calls x) ∧
    ∀ v, Scope (snapshot st) (pending e l.source) (.date l.source v :: l.calls x) := by
  have hn : TemporalMove.names (l.calls x) = [] := by
    unfold Loop.calls
    cases l.paired <;> rfl
  have hh : TemporalMove.hoist (l.calls x) = false := by
    unfold Loop.calls
    cases l.paired <;> rfl
  have impossible : (snapshot st).slot = .variableCell ∨ TemporalMove.hoist (l.calls x) = true →
      False := by rintro (h|h); cases h;rw [hh] at h;contradiction
  constructor
  · unfold Scope
    rw [hn]
    exact ⟨⟨rfl,fun _ h => nomatch h⟩,fun h => (impossible h).elim⟩
  · intro v
    unfold Scope
    change Pending (pending e l.source) (l.source :: TemporalMove.names (l.calls x)) ∧
      ((snapshot st).slot = .variableCell ∨ TemporalMove.hoist (l.calls x) = true →
        TemporalChain.Global (pending e l.source) TemporalMove.scratch)
    rw [hn]
    exact ⟨waiting _ _,fun h => (impossible h).elim⟩

end JsProof.Test262.TemporalRows

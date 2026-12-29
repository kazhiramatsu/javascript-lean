import Test262TemporalMoveScope

/-!
A successful initialization consumes the first pending binding.
In a chained example the single result cell can be a lexical
constant, the first write to a global var, or a later assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMove
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Expected Calendars At OptionAt)
open TemporalBoundary (Host Live Start Span)
open TemporalDay (Extension same grow)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)

open TopLevel (Env Goal)
open TemporalDay (bound Pending Initialized)
variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u : World S}
  {a b h : Calendars} {x : Start} {d : Amount} {i j : ObjectId} {v z : DateValue}
  {k : Key} {g : Goal} {arg : V} {item : Item}
open TemporalChain (Global Write)
variable {strict : Bool} {xs : List Statement} {m : Mode}
  {src first second : Key} {exp : Expected} {y : Scratch} {head : Statement}

theorem bind (strict : Bool)
    (sc : Scope st e (head::xs)) (s : State r c st e w a)
    (hn : names (head::xs) = k :: names xs)
    (hv : hoist (head::xs) = hoist xs)
    (rep : Represents r c w a item arg) :
    ∃ f, Initialized (.script strict) e k arg f ∧ Scope (st.insert k item) f xs ∧
      State r c (st.insert k item) f w a := by
  obtain ⟨p,mem⟩ := sc
  rw [hn] at p
  rw [hv] at mem
  obtain ⟨f,start,tail⟩ := p.start (.script strict) arg
  exact ⟨f,start,⟨tail,fun h => globalAfterInit (mem h) p start⟩,s.add start rep⟩

def ResultBinding (strict : Bool) (e : Env) (i : ObjectId) (f : Env) : Mode → Prop
  | .fixed => Initialized (.script strict) e scratch (.object i) f ∧
      f.read (.script strict) scratch = some (.object i)
  | .declare | .update => Write strict e scratch (.object i) f

theorem assignGlobal (strict : Bool) (s : State r c st e w a)
    (p : Pending e (names xs)) (global : Global e scratch) (i : ObjectId) :
    let after := {st with slot := Scratch.variableCell, tested := true}
    ∃ f, Write strict e scratch (.object i) f ∧ Scope after f xs ∧ State r c after f w a := by
  have vars : TemporalChain.Vars [scratch] e := by
    intro q hq
    cases hq with
    | head => exact global
    | tail _ t => cases t
  obtain ⟨f,assignment,more⟩ := TemporalChain.write strict (.object i) vars List.mem_cons_self
  refine ⟨f,assignment,⟨⟨p.fresh,?_⟩,fun _ => more _ List.mem_cons_self⟩,s.locals rfl ?_⟩
  · intro k hk
    unfold TemporalDay.found
    rw [assignment.locals]
    exact p.waiting _ hk
  · intro k v hv
    unfold bound TemporalDay.found
    rw [assignment.locals]
    exact hv

theorem assign (strict : Bool)
    (sc : Scope st e (.roundTrip m src first second exp :: xs)) (s : State r c st e w a)
    (i : ObjectId) (ok : change st.slot m = some y) :
    let after := {st with slot := y, tested := true}
    ∃ f, ResultBinding strict e i f m ∧ Scope after f xs ∧ State r c after f w a := by
  obtain ⟨p,mem⟩ := sc
  cases m with
  | fixed =>
    change Pending e (scratch::names xs) at p
    have hy : y = .constant := by cases eq : st.slot <;> rw [eq] at ok <;> cases ok <;> rfl
    subst y
    obtain ⟨f,start,tail⟩ := p.start (.script strict) (.object i)
    refine ⟨f,⟨start,(start.now.read _).1⟩,⟨tail,?_⟩,s.locals rfl start.keeps⟩
    rintro (bad|later)
    · cases bad
    · exact globalAfterInit (mem (.inr later)) p start
  | declare =>
    cases eq : st.slot <;> rw [eq] at ok <;> cases ok
    exact assignGlobal (xs := xs) strict s p (mem (.inr rfl)) i
  | update =>
    cases eq : st.slot <;> rw [eq] at ok <;> cases ok
    exact assignGlobal (xs := xs) strict s p (mem (.inl eq)) i

end JsProof.Test262.TemporalMove

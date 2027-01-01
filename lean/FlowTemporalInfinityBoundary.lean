import Test262TemporalInfinity

/-!
The legacy observer projects a World to heap nodes and a local event
log. It forgets the symbol supply, previous internal slots, and ambient
extra state. In particular, an observed conversion and the following
RangeError admit arbitrary final symbol numbers under the original
relation. No changes are made to that relation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInfinityComposition
open Objects Objects.Temporal TemporalInfinity
open TemporalInvalid (Site Live Ready)
open TemporalTypes (Part Bag)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open NumberHook (Hook Log)
variable {S : Type} {r : TemporalInvalid.Realm} {sym : SymbolId}
  {w t u z y d : World S} {i j b : ObjectId} {k : Part} {v : V}
  {more : List V} {a : Trial} {opt : Option Text} {p : TemporalInfinity.Program}
  {sign : Sign} {strict monitor : Bool}

def retag (t : World S) (n : Nat) : World S := {t with symbol := n}

theorem hidden {q : Hook} {log : Log} (seen : NumberHook.Observed q w [] t log)
    (slots : ObjectId → Option Payload) (extra : S) (n : Nat) :
    NumberHook.Observed q w []
      {t with internal := slots,heap := {t.heap with extra := extra},symbol := n} log :=
  seen

theorem retag_distinct (t : World S) : retag t (t.symbol+1) ≠ t :=
  fun eq => Nat.succ_ne_self _ (congrArg World.symbol eq)

theorem convert_retag (seen : Convert sym k sign y v d (expected k true)) (n : Nat) :
    Convert sym k sign y v (retag d n) (expected k true) := by
  generalize eq : expected k true = log at seen ⊢
  cases seen with
  | direct => cases eq
  | object ready sym label answer run => exact .object ready sym label answer run

theorem caught_retag (ok : TemporalInvalid.Caught r d t) (n : Nat) :
    TemporalInvalid.Caught r (retag d n) (retag t n) := by
  obtain ⟨j,raised,absent,node,blank,get⟩ := ok
  unfold TemporalInvalid.raiseRange at raised
  cases raised
  exact ⟨_,rfl,absent,node,blank,get⟩

theorem attempt_retag (watched : a.observed = true)
    (run : Attempt strict r sym p i j k sign opt a w t) (n : Nat) :
    Attempt strict r sym p i j k sign opt a w (retag t n) := by
  obtain ⟨u,z,y,d,v,b,more,h⟩ := run
  refine ⟨u,z,y,retag d n,v,b,more,h.probe,h.resolves,h.callable,h.member,h.evaluates,
    h.enters,h.first,h.reads,?_,?_,caught_retag h.caught n⟩
  · have before := h.number
    rw [watched] at before ⊢
    exact convert_retag before n
  · intro rest
    rw [gate,sign.notFinite]; rfl

end JsProof.Test262.TemporalInfinityComposition

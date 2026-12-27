import Test262TemporalOptionsTrace

/-!
Remember object identity from one iteration to the next. For
a difference call the receiver can be either binding. Evaluate
the two constructors in declaration order even when the second
object subsequently supplies the receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalOptions
open Objects Objects.Temporal
open Objects.Temporal.Options (Field Kind Step Group First Decision)
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open Values (Text)

variable {S : Type} {r : Realm} {w t : World S} {i j : ObjectId} {p : Program}
  {q : Request} {x : Text} {strict : Bool}

def Program.receiver (p : Program) (i j : ObjectId) := if p.receiverFirst then i else j
def Program.other (p : Program) (i j : ObjectId) := if p.receiverFirst then j else i

structure Pair (r : Realm) (w : World S) (p : Program) (i j : ObjectId) : Prop where
  first : Ready r w p.site.family i
  second : p.kind = .difference → Ready r w p.site.family j

theorem Pair.preserved (h : Pair r w p i j) (pres : w.extendsHeap t) :
    Pair r t p i j := ⟨h.first.preserved pres,fun diff => (h.second diff).preserved pres⟩

theorem Pair.receiver (h : Pair r w p i j) (ok : Checked p) :
    Ready r w p.site.family (p.receiver i j) := by
  unfold Program.receiver
  split
  · exact h.first
  · next later =>
    by_cases d : p.kind = .difference
    · exact h.second d
    · have aux := ok.aux
      rw [Program.auxiliary,ite_eq_right d,Bool.and_eq_true] at aux
      exact False.elim (later aux.2)

theorem Pair.other (h : Pair r w p i j) (d : p.kind = .difference) :
    Ready r w p.site.family (p.other i j) := by
  unfold Program.other
  split
  · exact h.second d
  · exact h.first

inductive Setup (r : Realm) (w : World S) (p : Program) : ObjectId → ObjectId → World S → Prop where
  | one {a u} : TemporalInvalid.New r w p.first.input a u →
      p.second = none → Setup r w p a a u
  | two {a b u v} {item : Fixture} :
      TemporalInvalid.New r w p.first.input a u → p.second = some item →
      TemporalInvalid.New r u item.input b v → Setup r w p a b v

theorem setup (r : Realm) (w : World S) (ok : Checked p) :
    ∃ i j u, Setup r w p i j u ∧ Pair r u p i j ∧ w.extendsHeap u := by
  obtain ⟨a,u,one,ready,wu⟩ := TemporalInvalid.new_value r w ok.input
  have aux := ok.aux
  unfold Program.auxiliary at aux
  split at aux
  · cases eq : p.second with
    | none => rw [eq] at aux; cases aux
    | some entry =>
      rw [eq] at aux
      obtain ⟨b,v,two,other,uv⟩ :=
        TemporalInvalid.new_value r u (x := entry.input) (f := p.site.family) aux
      exact ⟨a,b,v,.two one eq two,⟨ready.preserved uv,fun _ => other⟩,World.append wu uv⟩
  · rw [Bool.and_eq_true] at aux
    exact ⟨a,a,u,.one one (Option.isNone_iff_eq_none.mp aux.1),
      ⟨ready,fun _ => ready⟩,wu⟩

structure Context (r : Realm) (w : World S) (p : Program) (i j : ObjectId) : Prop where
  live : Live r p.site w
  clean : Clean r w
  pair : Pair r w p i j

theorem Context.preserved (h : Context r w p i j) (e : w.extendsHeap t) : Context r t p i j :=
  ⟨h.live.preserved e,h.clean.preserved e,h.pair.preserved e⟩

def Convert (r : Realm) (w : World S) (p : Program) (i j : ObjectId) (t : World S) : Prop :=
  if p.kind = .difference then TemporalInvalid.BeforeString r w (p.other i j) false t else w = t

theorem converted (h : Pair r w p i j) :
    ∃ t, Convert r w p i j t ∧ w.extendsHeap t := by
  unfold Convert
  by_cases diff : p.kind = .difference
  · obtain ⟨t,copy,later⟩ := TemporalInvalid.before false (h.other diff)
    exact ⟨t,by rw [ite_eq_left diff]; exact copy,later⟩
  · exact ⟨w,by rw [ite_eq_right diff],World.unchanged _⟩

end JsProof.Test262.TemporalOptions
